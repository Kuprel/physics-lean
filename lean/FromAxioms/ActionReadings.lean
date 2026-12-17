import FromAxioms.ExpansionReadings
import FromAxioms.WorkReadings
import FromAxioms.MassiveExpansion

/-!
# Reading the components of the local action

The readouts compare a resolved, nonzero component in different
spin frames and gauges. Equality of two real probabilities tests
the two quadratures of a complex number. The same comparison
calibrates reversal of a Yukawa process. In a finite quadratic
experiment, resolve each source before summing the amplitudes.
-/
namespace FromAxioms
noncomputable section
open Set ActionBasis ActionSeries SourceNode SpinorContractions

namespace ActionReadings

/-- The two descriptions use the same binary scale for either
quadrature. The scale need not be linear or shared across runs. -/
def same (x y : ℂ) : Prop :=
  ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ r, f r ∈ Icc (0:ℝ) 1) ∧
    A19 (fun (b : Bool) (_ : Unit) (i : Bool) =>
      let z := if b then x else y
      f (if i then z.re else z.im))

theorem equal {x y : ℂ} (h : same x y) : x = y := by
  obtain ⟨_,inj,_,lab⟩ := h
  exact Complex.ext (inj (lab true false () true)) (inj (lab true false () false))

def fields (w : Word) :=
  w.left.length + w.right.length + w.phi + w.dual + w.strength + w.curvature

def vectors (w : Word) := w.deriv + 2*w.strength + 4*w.curvature

/-- Split the spinor indices by the two basis vectors on each side.
The two descriptions compare the resulting diagonal weights on one
detected component. For a lone field strength test the antisymmetric
index pair on four spinors. -/
structure Component (q r : ℝ) (w : Word) : Prop where
  attached : Nonempty (Fin w.deriv → Fin (fields w))
  detected : ∃ z : ℂ, z ≠ 0 ∧
    (∀ θ, same (ChiralMeasure.rotation (charge q r w) θ * z) z) ∧
    ∃ a b c d : ℕ, w.left.length + vectors w = a+b ∧
      w.right.length + vectors w = c+d ∧
      ∀ u : ℂ, u ≠ 0 → same ((u^a * (star u)^c)*z) ((u^b * (star u)^d)*z)
  twoForm : w.strength = 1 → w.curvature = 0 → w.deriv = 0 →
    w.left = [] → w.right = [] →
    ∃ T : Tensor, (∃ x y u v, T x y u v ≠ 0) ∧
      (∀ x y u v, same (T x y u v) (-T y x v u)) ∧
      ∀ a b c d : ℂ, a*d-b*c = 1 → ∀ x y u v,
        same (T (act a b c d x) (act a b c d y)
          (act (star a) (star b) (star c) (star d) u)
          (act (star a) (star b) (star c) (star d) v)) (T x y u v)

variable {w : Word} {q r : ℝ}

theorem contractions (h : Component q r w) :
    acts w ∧ ActionCovariance.balanced w ∧ ActionCovariance.strength w ∧
    ∀ θ, ChiralMeasure.rotation (charge q r w) θ = 1 := by
  obtain ⟨z,hz,gauge,a,b,c,d,hl,hr,spin⟩ := h.detected
  refine ⟨?_,⟨a,b,c,d,hl,hr,fun u hu => mul_right_cancel₀ hz (equal (spin u hu))⟩,?_,?_⟩
  · intro hd
    obtain ⟨put⟩ := h.attached
    exact Nat.zero_lt_of_lt (put ⟨0,hd⟩).isLt
  · intro e₁ e₂ e₃ e₄ e₅
    obtain ⟨T,nonzero,alt,inv⟩ := h.twoForm e₁ e₂ e₃ e₄ e₅
    exact ⟨T,fun a b c d ht x y u v => equal (inv a b c d ht x y u v),
      fun x y u v => equal (alt x y u v),nonzero⟩
  · intro θ
    exact mul_right_cancel₀ hz ((equal (gauge θ)).trans (one_mul z).symm)

end ActionReadings
open ActionReadings
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {q r : ℝ}

/-- In a local expansion the blank coefficient is read against zero.
Reversing a Yukawa channel keeps the first quadrature and reverses
the sign of the second. -/
structure SourceNode.A19.actionTest (P : Word → M) (eval : Word → M → ℂ)
    (q r : ℝ) : Prop where
  resolved : ∀ w, P w ≠ 0 → Component q r w
  blank : ∀ w, same (eval w 0) 0
  reverse : ∀ w ∈ yukawa, same (eval (bar w) (P (bar w))) (star (eval w (P w)))

namespace ActionReadings

variable {P : Word → M} {eval : Word → M → ℂ}

theorem action_symmetries (lab : A19.actionTest P eval q r) :
    ActionSeries.symmetric P q r ∧ IntensityAction.Evaluation P eval := by
  refine ⟨⟨fun w hw => ?_,fun θ w => ?_⟩,
    ⟨fun w => equal (lab.blank w),fun w hw => equal (lab.reverse w hw)⟩⟩
  · obtain ⟨a,b,c,_⟩ := contractions (lab.resolved w hw)
    exact ⟨a,b,c⟩
  · by_cases hw : P w = 0
    · rw [hw,smul_zero]
    · rw [(contractions (lab.resolved w hw)).2.2.2 θ,one_smul]

open Charges

theorem leading {n : ℕ} (hn : 0 < n) (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (lab : A19.actionTest P eval q r) (gain : A19.fixedGain fun w => eval w (P w))
    {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ :=
  ExpansionReadings.leading P hn A B h₀ h₁ (action_symmetries lab).1 eval
    (action_symmetries lab).2 gain ht hs

end ActionReadings

section Gauge
open ConnectionJets
variable {I R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module R V]

def SourceNode.A19.gaugeTest (L : Submodule ℂ R) (f : Raw I R V → ℂ) : Prop :=
  ∀ j, legal L j → ∀ p h, shift L p h → same (f (change j p h)) (f j)

namespace ActionReadings

theorem gauge {L : Submodule ℂ R} {f : Raw I R V → ℂ} (lab : A19.gaugeTest L f) :
    gaugeInvariant L f :=
  fun j hj p h hs => equal (lab j hj p h hs)

theorem covariant {L : Submodule ℂ R} {f : Raw I R V → ℂ}
    (lab : A19.gaugeTest L f) (bracket : closed L) :
    ∃ g : Covariant I R V → ℂ, ∀ j, legal L j → f j = g (reduce j) :=
  (factor L f bracket).mp (gauge lab)

end ActionReadings
end Gauge

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Test the separate vertices before summing their contributions.
Compare the readout on a combined drive with the sum of the two
readings, and on a scaled drive with the scaled reading. -/
structure SourceNode.A19.sourceTest (vertex : ι → Word) (out : ι → E → ℂ)
    (q r : ℝ) : Prop where
  field : ∀ i, Nonempty (Fin (fields (vertex i)))
  resolved : ∀ i, Component q r (vertex i)
  add : ∀ i x y, same (out i (x+y)) (out i x + out i y)
  scale : ∀ i (a : ℝ) x, same (out i (a • x)) (a • out i x)

namespace ActionReadings
open MassiveExpansion FiniteGap Charges

variable {vertex : ι → Word} {out : ι → E → ℂ}

theorem allowed_vertices (lab : A19.sourceTest vertex out q r) :
    ∀ i, allowed q r (vertex i) := by
  intro i
  obtain ⟨slot⟩ := lab.field i
  exact ⟨Nat.zero_lt_of_lt slot.isLt,(contractions (lab.resolved i)).2⟩

variable [FiniteDimensional ℝ E]

def sources (lab : A19.sourceTest vertex out q r) (drive : ι → E) : Sources ι E where
  vertex := vertex
  source := drive
  readout i := LinearMap.toContinuousLinearMap
    ({ toFun := out i
       map_add' := fun x y => equal (lab.add i x y)
       map_smul' := fun a x => equal (lab.scale i a x) } : E →ₗ[ℝ] ℂ)

theorem source_readings (lab : A19.sourceTest vertex out q r) (drive : ι → E) :
    (∀ i, allowed q r ((sources lab drive).vertex i)) ∧
    (∀ i x, (sources lab drive).readout i x = out i x) :=
  ⟨allowed_vertices lab,fun _ _ => rfl⟩

/-- The finite quadratic model produces its own absolutely summable
series. Its sources only require tests on the original vertices. -/
theorem finite [Fintype ι] {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}
    {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
    (floor : A22 s) (work : A19.work B W F) (trials : A22.finiteTrials s g vac W)
    {read : ι → Massive B → ℂ} (lab : A19.sourceTest vertex read q r)
    (drive : ι → Massive B) :
    let G := FiniteGap.sector B (WorkReadings.stable_quadratic_energy floor work trials).1
    let A := sources lab drive
    ActionSeries.symmetric (action G A) q r ∧
    (∀ w, action G A (bar w) = star (action G A w)) ∧
    Summable (fun w => ‖action G A w‖) := by
  exact ⟨MassiveExpansion.invariant _ _ (source_readings lab drive).1,
    MassiveExpansion.conjugate _ _,MassiveExpansion.integrable_action _ _⟩

end ActionReadings
end
end FromAxioms
