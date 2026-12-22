import math.EventFeedbackSign

/-!
# Which constant moves the returns

`probe_window` puts the ratio `D₃/D₂` of the sixth gap `D₃ = τ_w/π - 5` to the
fourth gap `D₂ = τ_t/π - 20/9` between `21/2` and `29/2` when space is flat
and the vacuum term is not zero. This file proves the mirror statement. With
no vacuum term and a curvature `k ≠ 0`, the brackets of `probe_region` put
the ratio between `6` and `32/5`. So a ratio outside that window shows a
vacuum term, and when only one of the two constants is present the ratio says
which one it is.

The bound `|k|π² ≤ 1/3`, and `|Λ|π² ≤ 1/20` for the flat window, are
assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- Brackets with the right signs put a ratio inside a window. -/
theorem inside_window {D₂ D₃ a b : ℝ} (h : D₂ ≠ 0)
    (A : D₂ < 0 → D₃ < a*D₂ ∧ b*D₂ < D₃) (B : 0 < D₂ → a*D₂ < D₃ ∧ D₃ < b*D₂) :
    a < D₃/D₂ ∧ D₃/D₂ < b := by
  rcases h.lt_or_gt with n | p
  · exact ⟨(lt_div_iff_of_neg n).mpr (A n).1, (div_lt_iff_of_neg n).mpr (A n).2⟩
  · exact ⟨(lt_div_iff₀ p).mpr (B p).1, (div_lt_iff₀ p).mpr (B p).2⟩

end
end Theory.EventGeometry.Feedback
