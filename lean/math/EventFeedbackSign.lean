import math.EventFeedbackClosed
import math.EventFeedbackOpen

/-!
# The sign of the curvature

`EventFeedbackWindow` shows that a ratio `D₃/D₂` outside the open window from
`21/2` to `29/2` detects curvature, where `D₂ = τ_t/π - 20/9` and
`D₃ = τ_w/π - 5` compare the second and third returns of the probe with the
calibrated cubic. With the brackets of `EventFeedbackClosed` and
`EventFeedbackOpen`, the side of the window also gives the sign of the
curvature: below the window `k` and `D₂` have opposite signs, above it the same
sign.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The ratio test when the curvature term is positive. -/
theorem ratio_closed {k D₂ D₃ : ℝ} (kp : 0 < k) (D₀ : D₂ ≠ 0)
    (A : 0 < D₂ → 21/2*D₂ < D₃) (B : D₂ < 0 → 29/2*D₂ < D₃) :
    (D₃/D₂ ≤ 21/2 → k*D₂ < 0) ∧ (29/2 ≤ D₃/D₂ → 0 < k*D₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases D₀.lt_or_gt with n | p
    · exact mul_neg_of_pos_of_neg kp n
    · rw [div_le_iff₀ p] at h
      linarith [A p]
  · rcases D₀.lt_or_gt with n | p
    · rw [le_div_iff_of_neg n] at h
      linarith [B n]
    · exact mul_pos kp p

/-- The ratio test when the curvature term is negative. -/
theorem ratio_open {k D₂ D₃ : ℝ} (kn : k < 0) (D₀ : D₂ ≠ 0)
    (A : D₂ < 0 → D₃ < 21/2*D₂) (B : 0 < D₂ → D₃ < 29/2*D₂) :
    (D₃/D₂ ≤ 21/2 → k*D₂ < 0) ∧ (29/2 ≤ D₃/D₂ → 0 < k*D₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases D₀.lt_or_gt with n | p
    · rw [div_le_iff_of_neg n] at h
      linarith [A n]
    · exact mul_neg_of_neg_of_pos kn p
  · rcases D₀.lt_or_gt with n | p
    · exact mul_pos_of_neg_of_neg kn n
    · rw [le_div_iff₀ p] at h
      linarith [B p]

end
end Theory.EventGeometry.Feedback
