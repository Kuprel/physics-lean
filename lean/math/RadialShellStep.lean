import math.RadialShellFinite

/-!
# A dimension step by integration in energy

The boundary at the mass threshold only needs continuity. The
extra two powers of momentum absorb the derivative of the square
root in the interior.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem weight_zero (n : ℕ) (m t : ℝ) : weight n t m m = 0 := by
  simp [weight,momentum]

theorem weight_limit (n : ℕ) (m : ℝ) (p : 0 < t) :
    Tendsto (weight n t m) atTop (𝓝 0) := by
  have w := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n+1:ℕ):ℝ) t p
  simp only [rpow_natCast] at w
  refine squeeze_zero' (Eventually.of_forall (weight_nonneg n t m)) ?_ w
  filter_upwards [eventually_ge_atTop 0] with E q
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) (momentum_le q m) _) (exp_pos _).le

theorem momentum_diff (h : 0 ≤ m) (b : m < E) :
    HasDerivAt (momentum m) (E/momentum m E) E := by
  have q : 0 < E^2 - m^2 := sub_pos.mpr (pow_lt_pow_left₀ b h (by decide))
  refine ((((hasDerivAt_id' E).pow 2).sub_const (m^2)).sqrt q.ne').congr_deriv ?_
  norm_num [momentum]
  ring

theorem weight_diff (n : ℕ) (t : ℝ) (h : 0 ≤ m) (b : m < E) :
    HasDerivAt (weight (n+1) t m)
      ((2*(n:ℝ)+3)*(E*weight n t m E) - t*weight (n+1) t m E) E := by
  have w := momentum_pos h b
  refine (((momentum_diff h b).pow (2*(n+1)+1)).mul
    ((hasDerivAt_id' E).const_mul (-t)).exp).congr_deriv ?_
  simp only [Nat.add_sub_cancel,Pi.pow_apply,weight,show 2*(n+1)=2*n+1+1 by omega,
    pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

theorem step (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    (2*(n:ℝ)+3)*(∫ E in Ioi m, E*weight n t m E) = t*kernel (n+1) t m := by
  have c : Continuous (weight (n+1) t m) := by unfold weight momentum; fun_prop
  have i := first_finite n p h
  have j := finite (n+1) p h
  have u := integral_Ioi_of_hasDerivAt_of_tendsto c.continuousWithinAt
    (fun E (q : E ∈ Ioi m) => weight_diff n t h q)
    ((i.const_mul (2*(n:ℝ)+3)).sub (j.const_mul t)) (weight_limit _ _ p)
  rw [weight_zero,sub_zero,integral_sub (i.const_mul _) (j.const_mul _),
    integral_const_mul,integral_const_mul,sub_eq_zero] at u
  exact u

end
end Theory.RadialShell
