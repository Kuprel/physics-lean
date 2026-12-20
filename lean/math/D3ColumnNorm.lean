import math.D3Column

/-!
# Norms and successive falls of a single column

The unprojected squared norm is the falling factorial N!/(N−k)!.
Every permitted fall removes one box and has coefficient N−k+1.
The boundary at k=0 terminates the sequence.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset
open scoped InnerProductSpace Classical

variable {N k r : ℕ}

theorem unsigned_step (h : k+1 ≤ N) :
    unsigned (levels (singleColumn N (k+1) h)) =
      ((N-k:ℕ):ℝ) * unsigned (levels (singleColumn N k (by omega))) := by
  rw [← next_column h,unsigned,unsigned]
  let s := levels (singleColumn N (k+1) h)
  let i := firstLift h
  rw [← mul_prod_erase _ (fun j => ((s j).factorial:ℝ)) (mem_univ i),
    ← mul_prod_erase _ (fun j => (((Slater.lower s i 1) j).factorial:ℝ)) (mem_univ i),← mul_assoc]
  congr 1
  · rw [Slater.lower,Function.update_self,show s i = N-k from first_value h]
    have u : N-k = (N-k-1)+1 := by omega
    exact_mod_cast (show (N-k).factorial = (N-k)*(N-k-1).factorial by
      conv_lhs => rw [u,Nat.factorial_succ]
      rw [← u])
  exact prod_congr rfl fun j hj => by rw [Slater.lower,Function.update_of_ne (mem_erase.mp hj).1]

theorem unsigned_column (h : k ≤ N) :
    unsigned (levels (singleColumn N k h)) = (N.descFactorial k:ℝ) * unsigned (base N) := by
  induction k with
  | zero => simp [column_zero,rest]
  | succ k ih =>
    rw [unsigned_step h,ih,Nat.descFactorial_succ,Nat.cast_mul,mul_assoc]

theorem column_inner (h : k ≤ N) :
    ⟪signal N (columnTable N k h),signal N (columnTable N k h)⟫_ℂ = N.descFactorial k := by
  rw [columnTable,signal_ket,inner_smul_left,inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (BosonLevels.orthonormal.1 _),mul_one,magnitude_sq,
    unsigned_column,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (positive_product _).ne')]

theorem column_norm (h : k ≤ N) :
    ‖signal N (columnTable N k h)‖^2 = N.descFactorial k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_natCast]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans (column_inner h)

theorem iterated_fall (h : k ≤ N) (d : r ≤ k) :
    (fall N 1 ^ r) (columnTable N k h) =
      ((N-k+1:ℕ).ascFactorial r:ℂ) • columnTable N (k-r) (by omega) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have u : k-r = k-(r+1)+1 := by omega
    have v : N-(k-(r+1)) = (N-k+1)+r := by omega
    rw [pow_succ',Module.End.mul_apply,ih (by omega),map_smul]
    have z : columnTable N (k-r) (by omega) = columnTable N (k-(r+1)+1) (by omega) := by
      congr 1
    rw [z,fall_column,smul_smul,v,Nat.ascFactorial_succ,Nat.cast_mul,mul_comm]

theorem after_column (h : k ≤ N) :
    (fall N 1 ^ (k+1)) (columnTable N k h) = 0 := by
  rw [pow_succ',Module.End.mul_apply,iterated_fall h le_rfl,map_smul]
  have e : columnTable N (k-k) (by omega) = ket (zeroIndex positiveCharge) := by
    rw [columnTable,← column_zero N]
    congr 2
    omega
  have z : fall N 1 (ket (zeroIndex positiveCharge)) = 0 := (ket_constraint _).mpr rfl
  rw [e,z,smul_zero]

end
end Theory.Giant.Sea
