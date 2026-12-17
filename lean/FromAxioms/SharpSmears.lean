import FromAxioms.SliceApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A uniform estimate for products of time averages

The estimate applies after an arbitrary fixed insertion. Its complex
center permits averaging Ward identities one variable at a time.
-/
namespace FromAxioms.SharpSmears
open MeasureTheory Finset Function
open SmearFourth (Weak)
open BulkDistribution (Test Φ)
open BulkState (algebra state)
open SliceApprox (ρ bump smooth near)
open SliceSections (insert)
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

variable (ht : Weak t)

theorem one (f : Test) {s : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (a : algebra ht) {c : ℂ} {ε : ℝ}
    (p : ∀ u, s < u → u < s+r → ‖(state ht (insert ht f u * a) : ℂ) - c‖ ≤ ε) :
    ‖(state ht (Φ ht (smooth f s hr) * a) : ℂ) - c‖ ≤ ε := by
  have b := SliceApprox.compact f hs hr
  have e : (fun u => (state ht (insert ht (smooth f s hr) u * a) : ℂ)) =
      fun u => ρ s hr u • (state ht (insert ht f u * a) : ℂ) := by
    funext u
    rw [SliceApprox.linear,smul_mul_assoc,map_smul,smul_eq_mul,Complex.ofReal_mul,
      Complex.real_smul]
  rw [SliceIntegral.integral ht a b,← integral_complex_ofReal,e]
  exact average s hr (e ▸ (SliceIntegral.integrable ht a b).ofReal) p

theorem bound {s : Fin k → ℝ} (hs : ∀ i, 0 ≤ s i) (hr : 0 < r)
    (F : Fin k → Test) (S : Finset (Fin k)) (a : algebra ht) {c : ℂ} {ε : ℝ}
    (p : ∀ u : Fin k → ℝ, (∀ i ∈ S, s i < u i ∧ u i < s i+r) →
      ‖(state ht ((∏ i ∈ S, insert ht (F i) (u i))*a) : ℂ) - c‖ ≤ ε) :
    ‖(state ht ((∏ i ∈ S, Φ ht (smooth (F i) (s i) hr))*a) : ℂ) - c‖ ≤ ε := by
  induction S using Finset.induction_on generalizing a with
  | empty => simpa only [prod_empty] using p s (by simp)
  | @insert i S hi ih =>
    rw [prod_insert hi,mul_assoc]
    apply one ht _ (hs i) hr
    intro x hx hy
    rw [mul_left_comm]
    apply ih
    intro u hu
    have h : ∀ j ∈ Insert.insert i S, s j < update u i x j ∧ update u i x j < s j+r := by
      intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        rw [update_self]
        exact ⟨hx,hy⟩
      rw [update_of_ne (ne_of_mem_of_not_mem h hi)]
      exact hu j h
    have m := p (update u i x) h
    have b : (∏ j ∈ S, SliceSections.insert ht (F j) (update u i x j)) =
        ∏ j ∈ S, SliceSections.insert ht (F j) (u j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [prod_insert hi,update_self,b,mul_assoc,mul_left_comm] at m
    exact m

end
end FromAxioms.SharpSmears
