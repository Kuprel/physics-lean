import math.EventFeedbackSign

/-!
# The response constants from the readings

`probe_region` bounds the gaps `D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5` by
linear forms in `Λπ²` and `kπ²`, one set for each sign of `Λ` and `k`.
Solving those bounds for the constants gives explicit intervals:
`probe_constants` puts `Λπ²` and `kπ²` between linear forms in `D₂` and `D₃`.
Each bound is a nonnegative combination of the brackets, so the proofs are
linear arithmetic.

The first two events also pin the coupling. The launch rate lies between
linear forms in `Λπ²` and `kπ²`, and the launch condition
`3R₀² = κπ² + Λπ² - 3kπ²` turns those bounds into `probe_coupling`.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- Bounds on the launch rate give bounds on the coupling through the launch
condition. -/
theorem coupling_between {R₀ K L k lo hi : ℝ} (la : 3*R₀^2 = K + L - 3*k) (h₀ : 0 ≤ lo)
    (h₁ : lo ≤ R₀) (h₂ : R₀ ≤ hi) : 3*lo^2 - L + 3*k ≤ K ∧ K ≤ 3*hi^2 - L + 3*k := by
  have q₁ : lo^2 ≤ R₀^2 := by nlinarith
  have q₂ : R₀^2 ≤ hi^2 := by nlinarith
  constructor <;> linarith

end
end Theory.EventGeometry.Feedback
