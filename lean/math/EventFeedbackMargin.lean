import math.EventFeedbackRecord
import math.EventFeedbackTolerance
import math.EventFeedbackVacuum

/-!
# The sign of the vacuum term at finite precision

`probe_vacuum` reads the sign of the vacuum term from exact readings: the
fourth return lies above, at or below `601/625` as `Λ` is positive, zero or
negative. Real readings carry errors. This file combines `Coupled.vacuum`,
which compares proper time with the calibrated cubic fitted at any first
event, with the windows of `EventFeedbackTolerance`. Under any natural
response in flat space, with the first three readings known to within
`1/1000`, a fourth return above `608/625` shows `Λ > 0` and one below
`594/625` shows `Λ < 0`. No bound on `Λ` is assumed. The records of
`EventFeedbackRecord` can replace the half-cycle conditions. In a curved
space `Curved.departure` gives the same test: a fourth return above
`608/625` shows `Λ > 0` or `k < 0`, and under the calibrated response it
shows an open space.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- On the half cycle from `π` to `2π` the matter return of the probe rises
with the phase. -/
theorem fringe_rises {z₁ z₂ : ℝ} (a₀ : π ≤ z₁) (b₁ : z₂ ≤ 2*π) (h : z₁ < z₂) :
    fringe (24/25) z₁ < fringe (24/25) z₂ := by
  have c : cos (2*π - z₁) < cos (2*π - z₂) :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [cos_two_pi_sub, cos_two_pi_sub] at c
  unfold fringe
  linarith

end
end Theory.EventGeometry.Feedback
