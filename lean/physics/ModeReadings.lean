import physics.ModeReadingsModel
import physics.Axioms
import physics.ExperimentalConditions
import physics.TaggedReadings

namespace Theory.ModeReadings
noncomputable section
open Axioms ExperimentalConditions SpinStatistics PremiseLinks FieldLocality PulseCausality

variable {κ l : ℂ}

variable (q : Channel κ l) {ζ : ℝ}

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {R : Experiment Frame Site Link} {K : Controls Site G} {Ω : H}

theorem free_field_modes (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : TaggedExperiment R K Ω (kernel q) κ l (sign q) ζ) :
    GivenField (signal q ζ) (kernel q) κ l (sign q) ζ ∧
      ∀ c, Realizes R K Ω c ζ (signal q ζ) := by
  have mode := calculated q (ζ := ζ) w
  exact ⟨mode,TaggedReadings.realizes R K Ω lab mode⟩

theorem exchange (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : TaggedExperiment R K Ω (kernel q) κ l (sign q) ζ)
    (forward : A21 R.dt) (record : FieldDetection R K) (speed : A22 R.dt R.dist)
    (hz : ζ = 1 ∨ ζ = -1) :
    Microcausal (signal q ζ) ∧ ζ * sign q = -1 ∧ ‖κ‖ = ‖l‖ := by
  apply TaggedReadings.exchange R K Ω lab forward record speed (free_field_modes q w lab).1
    (fun B hb _ _ => invariant q B hb) _ hz
  cases q <;> simp [sign]
end
end Theory.ModeReadings
