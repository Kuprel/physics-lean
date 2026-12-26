import Mathlib
import math.Irreducible

/-!
# Dual witnesses for a lower bound on a linear response

The threshold is an arbitrary real number. Hahn–Banach supplies a
bounded scalar reading for each output vector, including zero.
-/
namespace Theory.ResponseEstimates
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
theorem equilibrium_iff {X : Type*} (f g : X → W) :
    (∀ x, ∀ ε : ℝ, 0 < ε → ‖f x - g x‖ ≤ ε) ↔ ∀ x, f x = g x := by
  constructor
  · intro h x
    by_contra hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    exact (half_lt_self hp).not_ge (h x _ (half_pos hp))
  · intro h x ε pos
    simpa [h x] using pos.le

theorem dual_gap_iff (K : ℝ) (H : W →L[ℝ] W) :
    (∀ z : W, z ≠ 0 → ∃ w : W →L[ℝ] ℝ, ‖w‖ ≤ ‖z‖ ∧ K * ‖z‖^2 ≤ w (H z)) ↔
      ∀ z : W, K * ‖z‖ ≤ ‖H z‖ := by
  constructor
  · intro test z
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨w,hw,t⟩ := test z hz
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    calc
      _ = K * ‖z‖^2 := by ring
      _ ≤ w (H z) := t
      _ ≤ ‖w (H z)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖w‖ * ‖H z‖ := w.le_opNorm _
      _ ≤ ‖z‖ * ‖H z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · intro gap z _
    obtain ⟨w,hw,eq⟩ := exists_dual_vector'' ℝ (H z)
    refine ⟨‖z‖ • w,?_,?_⟩
    · rw [norm_smul, norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) hw
    · change K * ‖z‖^2 ≤ ‖z‖ * w (H z)
      rw [eq]
      calc
        _ = ‖z‖ * (K * ‖z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gap z) (norm_nonneg _)

theorem gain_iff (A : W →L[ℝ] V) (B : V →L[ℝ] W) (c : ℝ) :
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b ≤ c ∧
      (∀ z, ‖A z‖ ≤ a * ‖z‖) ∧ ∀ x, ‖B x‖ ≤ b * ‖x‖) ↔ ‖A‖ * ‖B‖ ≤ c := by
  constructor
  · rintro ⟨a,b,ha,hb,hg,f,g⟩
    exact (mul_le_mul (A.opNorm_le_bound ha f) (B.opNorm_le_bound hb g)
      (norm_nonneg _) ha).trans hg
  · exact fun h => ⟨‖A‖,‖B‖,norm_nonneg _,norm_nonneg _,h,A.le_opNorm,B.le_opNorm⟩

end
end Theory.ResponseEstimates
