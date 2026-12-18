import math.ExpansionReadings
import math.EnergyTests
import math.IntensityAction
import math.WorkReadings
import math.MassiveExpansion

/-!
# Reading the components of the local action

The readouts compare a resolved, nonzero component in different
spin frames and gauges. Equality of two real probabilities tests
the two quadratures of a complex number. The same comparison
calibrates reversal of a Yukawa process. In a finite quadratic
experiment, resolve each source before summing the amplitudes.
-/
namespace Theory
noncomputable section
open Set ActionBasis ActionSeries SpinorContractions

namespace ActionReadings

def fields (w : Word) :=
  w.left.length + w.right.length + w.phi + w.dual + w.strength + w.curvature

def vectors (w : Word) := w.deriv + 2*w.strength + 4*w.curvature

/-- Split the spinor indices by the two basis vectors on each side.
The two descriptions compare the resulting diagonal weights on one
detected component. For a lone field strength test the antisymmetric
index pair on four spinors. -/
structure Compared (same : ℂ → ℂ → Prop) (q r : ℝ) (w : Word) : Prop where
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

theorem contractions_of_faithful {w : Word} {q r : ℝ} {cmp : ℂ → ℂ → Prop}
    (equal : ∀ {x y}, cmp x y → x = y) (h : Compared cmp q r w) :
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

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {q r : ℝ}

theorem action_of_components {P : Word → M} {eval : Word → M → ℂ}
    (resolved : ∀ w, P w ≠ 0 → Compared Eq q r w)
    (blank : ∀ w, eval w 0 = 0)
    (reverse : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w))) :
    ActionSeries.symmetric P q r ∧ IntensityAction.Evaluation P eval := by
  refine ⟨⟨fun w hw => ?_,fun θ w => ?_⟩,
    ⟨fun w => blank w,fun w hw => reverse w hw⟩⟩
  · obtain ⟨a,b,c,_⟩ := contractions_of_faithful (fun h => h) (resolved w hw)
    exact ⟨a,b,c⟩
  · by_cases hw : P w = 0
    · rw [hw,smul_zero]
    · rw [(contractions_of_faithful (fun h => h) (resolved w hw)).2.2.2 θ,one_smul]

theorem allowed_of_component {w : Word} (field : Nonempty (Fin (fields w)))
    (h : Compared Eq q r w) : MassiveExpansion.allowed q r w := by
  obtain ⟨slot⟩ := field
  exact ⟨Nat.zero_lt_of_lt slot.isLt,(contractions_of_faithful (fun h => h) h).2⟩

/-- No scalar contribution can be made of a single free two-form
with only scalar spectators. -/
def loneStrength (w : Word) : Prop :=
  w.strength = 1 ∧ w.curvature = 0 ∧ w.deriv = 0 ∧ w.left = [] ∧ w.right = []

/-- Separate the tests for an individual coefficient. The common nonzero
component can be chosen to be one after cancelling it from each comparison. -/
theorem compared_iff (q r : ℝ) (w : Word) :
    Compared Eq q r w ↔ acts w ∧ ActionCovariance.balanced w ∧ ¬ loneStrength w ∧
      ∀ θ, ChiralMeasure.rotation (charge q r w) θ = 1 := by
  constructor
  · intro h
    obtain ⟨attached,spin,tensor,phase⟩ := contractions_of_faithful (fun h => h) h
    refine ⟨attached,spin,?_,phase⟩
    rintro ⟨a,b,c,d,e⟩
    obtain ⟨T,inv,alt,x,y,u,v,nz⟩ := tensor a b c d e
    exact nz (ActionCovariance.alternating T inv alt x y u v)
  · rintro ⟨attached,spin,exclude,phase⟩
    obtain ⟨a,b,c,d,l,r,h⟩ := spin
    refine ⟨⟨fun i => ⟨0,attached (Nat.zero_lt_of_lt i.isLt)⟩⟩,
      ⟨1,one_ne_zero,fun θ => by rw [phase,one_mul],a,b,c,d,l,r,?_⟩,?_⟩
    · intro z hz
      rw [h z hz]
    · exact fun a b c d e => (exclude ⟨a,b,c,d,e⟩).elim

end ActionReadings
end
end Theory
