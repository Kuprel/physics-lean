import math.SliceApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A uniform estimate for products of time averages

The estimate applies after an arbitrary fixed insertion. Its complex
center permits averaging Ward identities one variable at a time.
-/
namespace Theory.SharpSmears
open MeasureTheory Finset Function

open BulkDistribution (Test)

open SliceApprox (ρ bump smooth near)

noncomputable section
variable {t r : ℝ} {k : ℕ}

theorem average (s : ℝ) (hr : 0 < r) {K : ℝ → ℂ}
    (a : Integrable (fun u => ρ s hr u • K u)) {c : ℂ} {ε : ℝ}
    (p : ∀ u, s < u → u < s+r → ‖K u - c‖ ≤ ε) :
    ‖(∫ u, ρ s hr u • K u) - c‖ ≤ ε := by
  have b : Integrable (ρ s hr) volume := (bump s hr).integrable_normed
  have h : (∫ u, ρ s hr u) = 1 := (bump s hr).integral_normed
  have e : (∫ u, ρ s hr u • K u) - c =
      ∫ u, (ρ s hr u • K u - ρ s hr u • c) := by
    rw [integral_sub a (b.smul_const c),integral_smul_const,h,one_smul]
  have m : (∫ u, ρ s hr u * ε) = ε := by rw [integral_mul_const,h,one_mul]
  rw [e]
  refine le_trans (norm_integral_le_of_norm_le (b.mul_const ε) ?_) m.le
  apply ae_of_all
  intro u
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (show 0 ≤ ρ s hr u from (bump s hr).nonneg_normed u)]
  by_cases q : ρ s hr u = 0
  · simp only [q,zero_mul,le_refl]
  have j := near s hr q
  exact mul_le_mul_of_nonneg_left (p u j.1 j.2) ((bump s hr).nonneg_normed u)

end
end Theory.SharpSmears
