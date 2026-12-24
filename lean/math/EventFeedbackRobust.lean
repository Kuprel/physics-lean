import math.EventFeedbackSign

/-!
# The fourth return with an unknown vacuum term and curvature

Three readings predict the fourth return `601/625` when the response is
calibrated and space is flat. This file shows that the prediction barely moves when the vacuum
term and the curvature are unknown but small, in a history that reaches light time `π`. The
brackets of `probe_region`, and in flat space those of `probe_interval`, keep
the gap `D₂ = τ_t/π - 20/9` within `3/100`. The matter phase at the second
event then stays within `9π/400` of `5π/3`, and the return within `7/1250` of
`601/625`. A fixed background forecasts `577/625` from the same light return.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A matter phase within `9π/400` of `5π/3` returns within `7/1250` of `601/625`. -/
theorem probe_band {z : ℝ} (h : |z - 5*π/3| ≤ π*(9/400)) :
    |fringe (24/25) z - 601/625| ≤ 7/1250 := by
  have p₁ := pi_lt_d2
  have c₅ : cos (5*π/3) = 1/2 := by
    rw [show 5*π/3 = -(π/3)+2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three]
  have d := (abs_cos_sub_cos_le z (5*π/3)).trans h
  rw [c₅] at d
  obtain ⟨d₀,d₁⟩ := abs_le.mp d
  unfold fringe
  rw [abs_le]
  constructor <;> linarith

end
end Theory.EventGeometry.Feedback
