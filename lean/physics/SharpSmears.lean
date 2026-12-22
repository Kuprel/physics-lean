import math.SharpSmears
import physics.SliceApprox

/-!
# A uniform estimate for products of time averages

The estimate applies after an arbitrary fixed insertion. Its complex
center permits averaging Ward identities one variable at a time.
-/
namespace Theory.SharpSmears
open MeasureTheory Finset Function
open SmearFourth (Weak)
open BulkDistribution (Test Φ)
open BulkState (algebra state)
open SliceApprox (ρ bump smooth near)
open SliceSections (insert)
noncomputable section
variable {t r : ℝ} {k : ℕ}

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
end Theory.SharpSmears
