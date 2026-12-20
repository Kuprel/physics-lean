import math.D3ColumnStep

/-!
# Control of a second-order center subtraction

The commutator supplies a lower bound for two rises on every
finite table. The falling-factorial formula bounds a rise after
a fall on a single column.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {N k r : ℕ}

theorem rise_norm (x : Table N) :
    ‖signal N (rise N 1 x)‖^2 = ‖signal N (fall N 1 x)‖^2 + N * ‖signal N x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  have t := adjoint 1 x (rise N 1 x)
  rw [commutator,map_add,inner_add_right,map_smul,inner_smul_right,
    ← inner_conj_symm (signal N x) (signal N (rise N 1 (fall N 1 x))),adjoint 1 (fall N 1 x) x] at t
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    map_pow,Complex.conj_ofReal] at t
  exact t

theorem double_rise (x : Table N) :
    (N:ℝ) * ‖signal N x‖ ≤ ‖signal N (rise N 1 (rise N 1 x))‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rise_norm,rise_norm,mul_pow,sq (N:ℝ),mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
    (Nat.cast_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))

theorem falls_norm (h : k ≤ N) (u : r ≤ k) :
    ‖signal N ((fall N 1 ^ r) (columnTable N k h))‖^2 =
      ((N-k+1:ℕ).ascFactorial r:ℝ) * ‖signal N (columnTable N k h)‖^2 := by
  rw [column_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans (after_falls h u)

theorem first_order_bound (h : k ≤ N) (u : 2 ≤ k) :
    ‖signal N (rise N 1 (fall N 1 (columnTable N k h)))‖ ≤
      2 * N * ‖signal N (columnTable N k h)‖ := by
  have a := falls_norm h (by omega : 1 ≤ k)
  have b := falls_norm h u
  simp only [pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,mul_one,add_zero] at a
  rw [sq (fall N 1),Module.End.mul_apply,Nat.ascFactorial_succ,Nat.ascFactorial_succ,
    Nat.ascFactorial_zero,mul_one,add_zero,Nat.cast_mul] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [rise_norm,a,b,mul_pow,mul_pow]
  have e : ((N-k+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show N-k+1 ≤ N by omega)
  have f : ((N-k+1+1:ℕ):ℝ) ≤ N := by exact_mod_cast (show N-k+1+1 ≤ N by omega)
  have g : ((N-k+1+1:ℕ):ℝ) * (N-k+1:ℕ) + N * (N-k+1:ℕ) ≤ 2^2 * (N:ℝ)^2 := by
    calc
      _ ≤ (N:ℝ)*N + N*N := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (N:ℝ)]
  rw [← mul_assoc (N:ℝ),← add_mul]
  exact mul_le_mul_of_nonneg_right g (sq_nonneg _)

end
end Theory.Giant.Sea
