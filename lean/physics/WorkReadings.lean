import physics.Axioms
import math.WorkReadings
import physics.EnergyTests
import physics.ExperimentalConditions
import physics.TrialBounds

namespace Theory
noncomputable section
open Set Axioms ExperimentalConditions FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
  {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}

namespace WorkReadings

/-- The spectrum can be open. A single fixed comparison tolerance
already suffices to exclude a negative quadratic direction. -/
theorem stable (floor : A24 s) (work : conservative B W)
    (test : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ e ∈ s g, e ≤ vac + (W x - W 0) + ε) :
    Stable B :=
  stable_of_lower work (TrialBounds.lower_of_approximation (f := fun x => W x - W 0)
    (floor g) test)

theorem stable_quadratic_energy
    (floor : A24 (fun _ : Unit => range (fun x => W x - W 0))) (lab : WorkCalibration B W F) :
    Stable B ∧ (∀ x, W x - W 0 = inner ℝ (B x) x) ∧
    (∀ u, 0 ≤ u → ∀ x, F u x = B x - u • x) :=
  ⟨stable_of_lower lab.1 (floor ()), diagonal lab.1, fun _ hu => kinetic lab.2 hu⟩

/-- In particular the unique measured solution, on removing the
zero modes, is the sum of the convergent series on the entire
interval from zero to half the lower bound `H.d` in squared frequency. -/
theorem heavy_mass_expansion [FiniteDimensional ℝ E]
    (floor : A24 (fun _ : Unit => range (fun x => W x - W 0)))
    (lab : WorkCalibration B W F)
    (x : Massive B) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    let H := sector B (stable_quadratic_energy floor lab).1
    (∃! y : Massive B, F (z * (H.d/2)) y = x) ∧
    HasSum (fun n : ℕ => z^n • H.term x n) (H.response x z) ∧
    F (z * (H.d/2)) (H.response x z) = x :=
  response (stable_quadratic_energy floor lab).1 lab.2 x hz
end WorkReadings
end
end Theory
