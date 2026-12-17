import FromAxioms.LaboratorySpectra

/-!
# The scale of the stationary heavy response

Residual forces can be compared to zero without measuring an inverse.
The work detector is a linear functional with gain at most the length
of the trial displacement. The energy scale enters that work test.
-/
namespace FromAxioms
noncomputable section
open PlanckResponse Scales SourceNode

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure SourceNode.A19.heavyTest (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W) : Prop where
  equilibrium : ∀ x, ∀ ε : ℝ, 0 < ε → ‖H (R x) - B x‖ ≤ ε
  work : ∀ z : W, z ≠ 0 → ∃ w : W →L[ℝ] ℝ, ‖w‖ ≤ ‖z‖ ∧ planckSq * ‖z‖^2 ≤ w (H z)
  gains : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b ≤ 1 ∧
    (∀ z, ‖A z‖ ≤ a * ‖z‖) ∧ ∀ x, ‖B x‖ ≤ b * ‖x‖

namespace ScaleReadings
variable {H : W →L[ℝ] W} {R : V →L[ℝ] W} {A : W →L[ℝ] V} {B : V →L[ℝ] W}

theorem collider_response_scale (h : A19.heavyTest H R A B) :
    (∀ x, H (R x) = B x) ∧ (∀ z, planckSq * ‖z‖ ≤ ‖H z‖) ∧ ‖A‖ * ‖B‖ ≤ 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x
    by_contra hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    linarith [h.equilibrium x _ (half_pos hp)]
  · intro z
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨w,hw,t⟩ := h.work z hz
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    calc
      _ = planckSq * ‖z‖^2 := by ring
      _ ≤ w (H z) := t
      _ ≤ ‖w (H z)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖w‖ * ‖H z‖ := w.le_opNorm _
      _ ≤ ‖z‖ * ‖H z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · obtain ⟨a,b,ha,hb,hg,f,g⟩ := h.gains
    exact (mul_le_mul (A.opNorm_le_bound ha f) (B.opNorm_le_bound hb g)
      (norm_nonneg _) ha).trans hg

theorem response (h : A19.heavyTest H R A B) : ‖A.comp R‖ ≤ 1 / planckSq := by
  obtain ⟨eq,gap,mix⟩ := collider_response_scale h
  exact LaboratorySpectra.coupled H R A B eq gap mix

theorem collider_bound (h : A19.heavyTest H R A B)
    {x y : V} {E : ℝ} (eq : y = x + E^2 • A (R y)) (energy : E^2 ≤ (13600 * GeV)^2) :
    ‖y-x‖ ≤ 1.31e-30 * ‖x‖ :=
  collider (A.comp R) eq (response h) energy

end ScaleReadings
end
end FromAxioms
