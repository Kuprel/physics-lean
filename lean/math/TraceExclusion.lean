import math.MatrixSingleParticle
import math.TraceTwoPoint

/-!
# Exact single-trace exclusion in the traceless oscillator

After projecting away lower products, the charge-p trace is zero
exactly for p above the rank. The allowed states have the finite
rank norm with the sea and the matrix vacuum normalized to one.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open CompletedFock
open scoped InnerProductSpace
variable {n p : ℕ}

theorem wave_norm (h : 1 < p) (hp : p ≤ n) :
    ‖wave h hp‖ ^ 2 = (p:ℝ)^2 / mass n p := by
  have hn : 0 < n := by omega
  have hm := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sea_vector_ne n))
  apply Complex.ofReal_injective
  have hh : ⟪wave h hp,wave h hp⟫_ℂ = (‖wave h hp‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← hh]
  change ⟪(wave h hp).val,(wave h hp).val⟫_ℂ = _
  rw [wave_val,inner_smul_left,inner_smul_right,normalized_norm hn (by omega),
    inner_self_eq_norm_sq_to_K,unitFactor,Complex.conj_ofReal,Complex.ofReal_inv,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  field_simp
  rw [mul_comm]
  rfl

variable [NeZero n]

theorem single_norm (n : ℕ) [NeZero n] (h : 1 < p) :
    ‖single n p‖ ^ 2 = twoPoint n p := by
  by_cases hp : p ≤ n
  · rw [← (unitary n).norm_map, single_image h hp,wave_norm h hp,twoPoint_eq hp h]
  · rw [single_above (lt_of_not_ge hp),norm_zero,zero_pow (by decide),twoPoint,if_neg hp]

theorem exclusion (h : 1 < p) : single n p = 0 ↔ n < p := by
  refine ⟨fun e => ?_,single_above⟩
  by_contra! hp
  have s := twoPoint_pos hp h
  rw [← single_norm n h,e,norm_zero] at s
  norm_num at s

theorem trace_criterion (h : 1 < p) : productState n [p] ∈ multi n p ↔ n < p := by
  exact ⟨fun e => (exclusion h).mp (projected_zero e),raw_above⟩

end
end Theory.MatrixOscillator.Slater
