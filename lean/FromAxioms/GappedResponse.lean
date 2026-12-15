import FromAxioms.DerivativeExpansion

/-!
# Eliminating a finite sector with a mass gap

The parameters are masses, mixing strengths, and the operators obtained
by coupling to the heavy fields. The smallest squared mass supplies the
expansion scale. The operator norm bound is a conclusion.
-/
namespace FromAxioms.GappedResponse
noncomputable section
open DerivativeExpansion

variable {ι V : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M g : ι → ℝ) (B : ι → V →L[ℝ] V)

def gap := Finset.univ.inf' Finset.univ_nonempty (fun i => (M i)^2)

theorem gap_le (i : ι) : gap M ≤ (M i)^2 :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem positive (hm : ∀ i, 0 < M i) : 0 < gap M :=
  (Finset.lt_inf'_iff _).mpr fun i _ => pow_pos (hm i) _

def coeff (n : ℕ) : V →L[ℝ] V :=
  ∑ i, ((g i)^2 * (gap M / (M i)^2)^(n+1)) • B i

def budget := ∑ i, (g i)^2 * ‖B i‖

theorem bound (hm : ∀ i, 0 < M i) (n : ℕ) :
    ‖coeff M g B n‖ ≤ budget g B := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hp := positive M hm
  have hi : 0 < M i := hm i
  have ht : gap M / (M i)^2 ≤ 1 := (div_le_one (by positivity)).mpr (gap_le M i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) ht)) (norm_nonneg _)

def response (E : ℝ) (x : V) :=
  ∑ i, ((g i)^2 * E^2 / ((M i)^2 - E^2)) • B i x

theorem series (hm : ∀ i, 0 < M i) {E : ℝ} (he : E^2 < gap M) (x : V) :
    HasSum (correction (coeff M g B) (E^2 / gap M) x) (response M g B E x) := by
  have hp := positive M hm
  have hs (i : ι) : HasSum (fun n : ℕ => (E^2 / (M i)^2)^(n+1) • ((g i)^2 • B i x))
      (((g i)^2 * E^2 / ((M i)^2 - E^2)) • B i x) := by
    have h := he.trans_le (gap_le M i)
    have hmi : 0 < (M i)^2 := (sq_nonneg _).trans_lt h
    have ht := (div_lt_one hmi).mpr h
    have h' := (hasSum_geometric_of_lt_one (by positivity) ht).mul_left (E^2 / (M i)^2)
    have ha : E^2 / (M i)^2 * (1 - E^2 / (M i)^2)⁻¹ = E^2 / ((M i)^2 - E^2) := by
      rw [← div_eq_mul_inv, ← div_div_div_cancel_right₀ hmi.ne' (E^2) ((M i)^2-E^2),
        sub_div, div_self hmi.ne']
    rw [ha] at h'
    have h₁ := h'.smul_const ((g i)^2 • B i x)
    rw [smul_smul, div_mul_eq_mul_div, mul_comm (E^2)] at h₁
    simpa only [pow_succ'] using h₁
  unfold response
  convert hasSum_sum (s := Finset.univ) (fun i _ => hs i) using 1
  funext n
  rw [correction, coeff, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_smul, smul_smul, mul_left_comm,
    ← mul_pow, div_mul_div_cancel₀ hp.ne', mul_comm]

theorem estimate [CompleteSpace V] (hm : ∀ i, 0 < M i) {E : ℝ} (he : E^2 < gap M) (x : V) :
    ‖response M g B E x‖ ≤ budget g B * ‖x‖ * E^2 / (gap M - E^2) := by
  have hp := positive M hm
  have ht := (div_lt_one hp).mpr he
  have h := (error_bound _ x (bound M g B hm) (by positivity) ht).2
  rw [(series M g B hm he x).tsum_eq] at h
  refine h.trans_eq ?_
  rw [← mul_div_assoc, ← div_div_div_cancel_right₀ hp.ne' (budget g B * ‖x‖ * E^2)
    (gap M - E^2), sub_div, div_self hp.ne']

end
end FromAxioms.GappedResponse
