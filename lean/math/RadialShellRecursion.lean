import math.RadialShellStep

/-!
# The second radial identity on one mass shell

One further integration by parts replaces the energy squared by
mass squared plus spatial momentum squared.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem raise_weight (n : ℕ) (t : ℝ) (h : 0 ≤ m) (b : m ≤ E) :
    weight (n+1) t m E = (E^2-m^2)*weight n t m E := by
  rw [weight,weight,show 2*(n+1)+1=2+(2*n+1) by omega,pow_add,square h b,mul_assoc]

theorem next_diff (n : ℕ) (t : ℝ) (h : 0 ≤ m) (b : m < E) :
    HasDerivAt (fun x => x*weight (n+1) t m x)
      ((2*(n:ℝ)+4)*weight (n+1) t m E + ((2*(n:ℝ)+3)*m^2)*weight n t m E -
        t*(E*weight (n+1) t m E)) E := by
  refine ((hasDerivAt_id' E).mul (weight_diff n t h b)).congr_deriv ?_
  rw [raise_weight n t h b.le]
  ring

theorem next_limit (n : ℕ) (m : ℝ) (p : 0 < t) :
    Tendsto (fun E => E*weight n t m E) atTop (𝓝 0) := by
  have w := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n+1+1:ℕ):ℝ) t p
  simp only [rpow_natCast] at w
  refine squeeze_zero' ?_ ?_ w
  · filter_upwards [eventually_ge_atTop 0] with E q using mul_nonneg q (weight_nonneg _ _ _ _)
  filter_upwards [eventually_ge_atTop 0] with E q
  rw [weight,pow_succ' E (2*n+1),mul_assoc E (E^(2*n+1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg _) (momentum_le q m) _) (exp_pos _).le) q

theorem recursion_raw (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    (2*(n:ℝ)+4)*kernel (n+1) t m + ((2*(n:ℝ)+3)*m^2)*kernel n t m =
      t*(∫ E in Ioi m, E*weight (n+1) t m E) := by
  have c : Continuous (fun E => E*weight (n+1) t m E) := by unfold weight momentum; fun_prop
  have i := (finite (n+1) p h).const_mul (2*(n:ℝ)+4)
  have j := (finite n p h).const_mul ((2*(n:ℝ)+3)*m^2)
  have k := (first_finite (n+1) p h).const_mul t
  have u := integral_Ioi_of_hasDerivAt_of_tendsto c.continuousWithinAt
    (fun E (q : E ∈ Ioi m) => next_diff n t h q) ((i.add j).sub k) (next_limit _ _ p)
  rw [weight_zero,mul_zero,sub_zero,integral_sub (i.fun_add j) k,integral_add i j,
    integral_const_mul,integral_const_mul,integral_const_mul,sub_eq_zero] at u
  exact u

theorem recursion (n : ℕ) (p : 0 < t) (h : 0 ≤ m) :
    (2*(n:ℝ)+4)*kernel (n+1) t m + (2*(n:ℝ)+3)*(m^2*kernel n t m) =
      t*(t/(2*((n+1:ℕ):ℝ)+3)*kernel (n+1+1) t m) := by
  rw [← mul_assoc _ (m^2),recursion_raw n p h]
  congr 1
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  exact step (n+1) p h

end
end Theory.RadialShell
