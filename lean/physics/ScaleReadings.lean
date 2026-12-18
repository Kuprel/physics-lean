import math.ResponseEstimates
import physics.LaboratorySpectra
import physics.PlanckResponse
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open PlanckResponse Scales ExperimentalConditions

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace ScaleReadings
variable {H : W →L[ℝ] W} {R : V →L[ℝ] W} {A : W →L[ℝ] V} {B : V →L[ℝ] W}

/-- Scalar test witnesses and separate gain constants follow from the
norm bounds. Conversely they suffice to certify the same response. -/
theorem calibrated_iff (K : ℝ) : HeavyResponse K H R A B ↔
    (∀ x, ∀ ε : ℝ, 0 < ε → ‖H (R x) - B x‖ ≤ ε) ∧
    (∀ z : W, z ≠ 0 → ∃ w : W →L[ℝ] ℝ, ‖w‖ ≤ ‖z‖ ∧ K * ‖z‖^2 ≤ w (H z)) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b ≤ 1 ∧
      (∀ z, ‖A z‖ ≤ a * ‖z‖) ∧ ∀ x, ‖B x‖ ≤ b * ‖x‖ := by
  have e := ResponseEstimates.equilibrium_iff (fun x => H (R x)) B
  have d := ResponseEstimates.dual_gap_iff K H
  have g := ResponseEstimates.gain_iff A B 1
  exact ⟨fun h => ⟨e.mpr h.equilibrium,d.mpr h.work,g.mpr h.gains⟩,
    fun h => ⟨e.mp h.1,d.mp h.2.1,g.mp h.2.2⟩⟩

theorem collider_response_scale (h : HeavyResponse planckSq H R A B) :
    (∀ x, H (R x) = B x) ∧ (∀ z, planckSq * ‖z‖ ≤ ‖H z‖) ∧ ‖A‖ * ‖B‖ ≤ 1 :=
  ⟨h.equilibrium,h.work,h.gains⟩

theorem response (h : HeavyResponse planckSq H R A B) : ‖A.comp R‖ ≤ 1 / planckSq := by
  obtain ⟨eq,gap,mix⟩ := collider_response_scale h
  exact LaboratorySpectra.coupled H R A B eq gap mix

theorem collider_bound (h : HeavyResponse planckSq H R A B)
    {x y : V} {E : ℝ} (eq : y = x + E^2 • A (R y)) (energy : E^2 ≤ (colliderGeV * GeV)^2) :
    ‖y-x‖ ≤ 1.31e-30 * ‖x‖ :=
  collider (A.comp R) eq (response h) energy
end ScaleReadings
end
end Theory
