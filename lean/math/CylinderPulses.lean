import math.BilocalComparison

/-!
# A cylinder source with a prescribed temporal profile

Take the zero radial parameter on the free cylinder. Its lowest mode
generates the driven tower inside the two full singlet sectors.
-/
namespace Theory.Cylinder.Singlet
noncomputable section
set_option autoImplicit false
open AdSFive BilocalSource SingletFamilies HamiltonianDictionary
open PacketFamily (state flow transition)

theorem ground_mode (p : Sphere) : Mode shift field (ground p) := by
  refine ⟨ground_unit p,fun t => ?_⟩
  rw [ground_phase]
  simp [QuantumField.phase,EventGeometry.Feedback.phase]

variable {N : ℕ} (h : 2 ≤ N) (p : Sphere)

theorem pulse_survival (u : ℝ) :
    ‖leftAnswer (positive h) stationary (ground_mode p) (Squeezing.resonant u)‖^2 =
      (Real.cosh u ^ (N^2 - 1))⁻¹ ∧
    ‖rightAnswer (positive h) stationary (ground_mode p) (Squeezing.resonant u)‖^2 =
      (Real.cosh u ^ (N^2 - 1))⁻¹ :=
  survival (positive h) stationary (ground_mode p) u

set_option maxHeartbeats 600000 in
theorem pulse_dictionary :
    let D := N^2 - 1
    UnsolvedTargets.duality (state (collective D field) vac) (state (SingletFamilies.boundary D field) vac)
      (action (flow (stationary_collective D stationary)))
      (action (flow (stationary_boundary D stationary)))
      (fun i => transition (collective D field) i)
      (fun i => transition (SingletFamilies.boundary D field) i)
      (leftAnswer (positive h) stationary (ground_mode p))
      (rightAnswer (positive h) stationary (ground_mode p)) :=
  comparison (positive h) stationary (ground_mode p)

end
end Theory.Cylinder.Singlet
