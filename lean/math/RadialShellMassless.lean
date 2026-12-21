import math.RadialShellFinite

/-!
# The massless kernel and uniform power bound

The zero shell fixes the normalization in every dimension. Every
other shell lies below the zero shell at positive time.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem kernel_pos (n : ℕ) (p : 0 < t) (h : 0 ≤ m) : 0 < kernel n t m := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (weight_nonneg n t m))
    (finite n p h)).mpr
  have c : Ioi m ⊆ Function.support (weight n t m) :=
    fun _ b => (mul_pos (pow_pos (momentum_pos h b) _) (exp_pos _)).ne'
  rw [Set.inter_eq_self_of_subset_right c,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem massless (n : ℕ) (p : 0 < t) :
    kernel n t 0 = ((2*n+1).factorial:ℝ)/t^(2*n+2) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < ((2*n+1:ℕ):ℝ)+1) p
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one] at h
  simp only [Real.rpow_natCast,one_div,inv_pow,mul_comm _ ((Nat.factorial _):ℝ),
    ← div_eq_mul_inv] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun E q => ?_
  rw [weight,momentum,zero_pow (by decide : 2 ≠ 0),sub_zero,
    Real.sqrt_sq (mem_Ioi.mp q).le,neg_mul]

theorem mass_bound (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    kernel n t m ≤ ((2*n+1).factorial:ℝ)/t^(2*n+2) := by
  rw [← massless n p]
  have w := finite n p (le_refl 0)
  refine le_trans ?_ (setIntegral_mono_set w (ae_of_all _ (weight_nonneg _ _ _))
    (Eventually.of_forall (Ioi_subset_Ioi h)))
  refine integral_mono_ae (finite _ p h) (w.mono_set (Ioi_subset_Ioi h)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E b
  have u := h.trans (mem_Ioi.mp b).le
  rw [weight,weight,show momentum 0 E = E by simp [momentum,Real.sqrt_sq u]]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) (momentum_le u m) _) (exp_pos _).le

theorem kernel_limit (n : ℕ) (h : 0 ≤ m) :
    Tendsto (fun t => kernel n t m) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => kernel_nonneg _ _ _)
    ((eventually_gt_atTop 0).mono fun _ p => mass_bound n p h) ?_
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))

end
end Theory.RadialShell
