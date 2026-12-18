import physics.Axioms
import math.ActionReadings
import math.MeasurableGain
import math.ExpansionBounds
import physics.EnergyTests
import physics.ExperimentalConditions
import physics.MassiveExpansion
import physics.QuadratureReadings
import physics.WorkReadings

namespace Theory
noncomputable section
open Set ActionBasis ActionSeries Axioms ExperimentalConditions SpinorContractions

open ActionReadings in
theorem ExperimentalConditions.VertexTests.compared {q r : ℝ} {w : Word} (h : VertexTests q r w)
    (attached : acts w) : Compared Eq q r w :=
  (compared_iff q r w).mpr ⟨attached,h.spin,h.single,fun θ => equal (h.phase θ)⟩

namespace ActionReadings

variable {w : Word} {q r : ℝ}

theorem contractions (h : Compared same q r w) :
    acts w ∧ ActionCovariance.balanced w ∧ ActionCovariance.strength w ∧
    ∀ θ, ChiralMeasure.rotation (charge q r w) θ = 1 :=
  contractions_of_faithful (@equal) h
end ActionReadings
open ActionReadings
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {q r : ℝ}

namespace ActionReadings

variable {P : Word → M} {eval : Word → M → ℂ}

theorem action_symmetries (lab : CoefficientReadings P eval q r) :
    ActionSeries.symmetric P q r ∧ IntensityAction.Evaluation P eval := by
  exact action_of_components (fun w hw => (lab.resolved w hw).compared (lab.attached w hw))
    (fun w => equal (lab.blank w)) (fun w hw => equal (lab.reverse w hw))

open Charges

theorem leading {n : ℕ} (hn : 0 < n) (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (lab : CoefficientReadings P eval q r) (gain : ExpansionReadings.BoundedMasks fun w => eval w (P w))
    {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ :=
  ExpansionReadings.leading P hn A B h₀ h₁ (action_symmetries lab).1 eval
    (action_symmetries lab).2 gain ht hs
end ActionReadings

section Gauge
open ConnectionJets
variable {I R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module R V]

namespace ActionReadings

/-- This gauge comparison is a family of frame tests. -/
def gaugeTest (L : Submodule ℂ R) (f : Raw I R V → ℂ) : Prop :=
  ∀ j, legal L j → ∀ p h, shift L p h → same (f (change j p h)) (f j)

theorem gauge_iff {L : Submodule ℂ R} {f : Raw I R V → ℂ} :
    gaugeTest L f ↔ gaugeInvariant L f := by
  rw [gaugeTest,compared_eq]
  rfl

theorem gauge {L : Submodule ℂ R} {f : Raw I R V → ℂ} (lab : gaugeTest L f) :
    gaugeInvariant L f :=
  gauge_iff.mp lab

theorem covariant {L : Submodule ℂ R} {f : Raw I R V → ℂ}
    (lab : gaugeTest L f) (bracket : closed L) :
    ∃ g : Covariant I R V → ℂ, ∀ j, legal L j → f j = g (reduce j) :=
  (factor L f bracket).mp (gauge lab)
end ActionReadings
end Gauge

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ActionReadings
open MassiveExpansion FiniteGap Charges

variable {vertex : ι → Word} {out : ι → E → ℂ}

theorem allowed_vertices (lab : SourceReadings vertex out q r) :
    ∀ i, allowed q r (vertex i) := by
  intro i
  obtain ⟨slot⟩ := lab.field i
  exact allowed_of_component ⟨slot⟩
    ((lab.resolved i).compared (fun _ => Nat.zero_lt_of_lt slot.isLt))

variable [FiniteDimensional ℝ E]

def sources (lab : SourceReadings vertex out q r) (drive : ι → E) : Sources ι E where
  vertex := vertex
  source := drive
  readout i := LinearMap.toContinuousLinearMap
    ({ toFun := out i
       map_add' := fun x y => equal (lab.add i x y)
       map_smul' := MeasurableGain.scale_of_measurable (out i) (fun x y => equal (lab.add i x y)) (lab.scan i) } : E →ₗ[ℝ] ℂ)

theorem source_readings (lab : SourceReadings vertex out q r) (drive : ι → E) :
    (∀ i, allowed q r ((sources lab drive).vertex i)) ∧
    (∀ i x, (sources lab drive).readout i x = out i x) :=
  ⟨allowed_vertices lab,fun _ _ => rfl⟩

/-- The finite quadratic model produces its own absolutely summable
series. Its sources only require tests on the original vertices. -/
theorem finite [Fintype ι]
    {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
    (floor : A26 (fun _ : Unit => range (fun x => W x - W 0))) (work : WorkCalibration B W F)
    {read : ι → Massive B → ℂ} (lab : SourceReadings vertex read q r)
    (drive : ι → Massive B) :
    let G := FiniteGap.sector B (WorkReadings.stable_quadratic_energy floor work).1
    let A := sources lab drive
    ActionSeries.symmetric (action G A) q r ∧
    (∀ w, action G A (bar w) = star (action G A w)) ∧
    Summable (fun w => ‖action G A w‖) := by
  exact ⟨MassiveExpansion.invariant _ _ (source_readings lab drive).1,
    MassiveExpansion.conjugate _ _,MassiveExpansion.integrable_action _ _⟩
end ActionReadings
end
end Theory
