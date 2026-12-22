import math.ModeApplications
import physics.Axioms
import physics.ExperimentalConditions
import physics.ModeReadings
import physics.MassiveSpinorField

namespace Theory.ModeApplications
noncomputable section
open Axioms ExperimentalConditions SpinStatistics PremiseLinks FieldLocality PulseCausality ModeReadings

variable {Frame Link Site H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {R : Experiment Frame Site Link} {K : Controls Site G} {Ω : H}
  {κ l : ℂ} {ζ : ℝ}

/-- The two coefficients belong to the calculated massless scalar contraction. -/
theorem scalar (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : TaggedExperiment R K Ω ScalarField.D κ l 1 ζ)
    (forward : A21 R.dt) (record : FieldDetection R K) (speed : A22 R.dt R.dist)
    (hz : ζ = 1 ∨ ζ = -1) :
    Microcausal (ScalarField.C κ l ζ) ∧ ζ = -1 ∧ ‖κ‖ = ‖l‖ := by
  obtain ⟨causal,sgn,norm⟩ := exchange (.massless κ l) w lab forward record speed hz
  exact ⟨causal,by simpa [sign] using sgn,norm⟩

/-- The bracket convention gives exchange multiplier -ζ. Matching a
many-body amplitude to that multiplier is an explicit hypothesis. -/
theorem exclusion {m : ℝ} (hm : 0 < m) (i : Fin 2) (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : TaggedExperiment R K Ω (MassiveSpinorField.D m) κ l (-1) ζ)
    (forward : A21 R.dt) (record : FieldDetection R K) (speed : A22 R.dt R.dist)
    (hz : ζ = 1 ∨ ζ = -1) {α : Type*} {N : ℕ} (ψ : (Fin N → α) → ℂ)
    (matchSign : ∀ x a b, a ≠ b → ψ (x ∘ Equiv.swap a b) = -(ζ : ℂ) * ψ x) :
    ζ = 1 ∧ ∀ (x : Fin N → α) (a b : Fin N), a ≠ b → x a = x b → ψ x = 0 := by
  have sgn := (exchange (.spinor m hm i κ l) w lab forward record speed hz).2.1
  have one : ζ = 1 := by simpa [sign] using sgn
  exact ⟨one,Exchange.pauli_exclusion_many ψ (by simpa [one] using matchSign)⟩

/-- The spinor experiment excludes repeated labels for every seed amplitude. -/
theorem pauli {m : ℝ} (hm : 0 < m) (i : Fin 2) (w : κ ≠ 0 ∨ l ≠ 0)
    (lab : TaggedExperiment R K Ω (MassiveSpinorField.D m) κ l (-1) ζ)
    (forward : A21 R.dt) (record : FieldDetection R K) (speed : A22 R.dt R.dist)
    (hz : ζ = 1 ∨ ζ = -1) {α : Type*} {N : ℕ} (φ : (Fin N → α) → ℂ)
    (x : Fin N → α) (a b : Fin N) (hne : a ≠ b) (same : x a = x b) :
    amplitude ζ φ x = 0 :=
  (exclusion hm i w lab forward record speed hz _ (swap hz φ)).2 x a b hne same
end
end Theory.ModeApplications
