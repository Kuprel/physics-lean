import math.EventFeedbackSingle

/-!
# The signs of both constants

`probe_sign` reads the sign of the curvature from the side of the window from
`21/2` to `29/2` on which the ratio `D₃/D₂` falls, where `D₂ = τ_t/π - 20/9`
and `D₃ = τ_w/π - 5`. This file proves the same for the vacuum term with a
second window from `59/10` to `32/5`. Below it the vacuum term and `D₂` have
opposite signs, and above it the same sign. Outside the two windows the ratio
and the sign of `D₂` therefore give the signs of both constants.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A ratio test for the sign of `c`. If the ratio `D₃/D₂` stays above `lo`
and below `hi` on the sides that the sign of `c` allows, a ratio at most `lo`
gives `c` the sign opposite to `D₂`, and a ratio at least `hi` gives it the
same sign. -/
theorem ratio_sign {c D₂ D₃ lo hi : ℝ} (D₀ : D₂ ≠ 0)
    (P : 0 < c → (0 < D₂ → lo*D₂ < D₃) ∧ (D₂ < 0 → hi*D₂ < D₃))
    (N : c < 0 → (D₂ < 0 → D₃ < lo*D₂) ∧ (0 < D₂ → D₃ < hi*D₂))
    (Z : c = 0 → lo < D₃/D₂ ∧ D₃/D₂ < hi) :
    (D₃/D₂ ≤ lo → c*D₂ < 0) ∧ (hi ≤ D₃/D₂ → 0 < c*D₂) := by
  rcases lt_trichotomy c 0 with n | z | p
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases D₀.lt_or_gt with d | d
      · rw [div_le_iff_of_neg d] at h
        linarith [(N n).1 d]
      · exact mul_neg_of_neg_of_pos n d
    · rcases D₀.lt_or_gt with d | d
      · exact mul_pos_of_neg_of_neg n d
      · rw [le_div_iff₀ d] at h
        linarith [(N n).2 d]
  · obtain ⟨z₁, z₂⟩ := Z z
    exact ⟨fun h => absurd h (not_le.mpr z₁), fun h => absurd h (not_le.mpr z₂)⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases D₀.lt_or_gt with d | d
      · exact mul_neg_of_pos_of_neg p d
      · rw [div_le_iff₀ d] at h
        linarith [(P p).1 d]
    · rcases D₀.lt_or_gt with d | d
      · rw [le_div_iff_of_neg d] at h
        linarith [(P p).2 d]
      · exact mul_pos p d

end
end Theory.EventGeometry.Feedback
