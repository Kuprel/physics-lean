import math.D3ColumnNorm
import math.D3Projector

/-!
# Exact weight left after traceless projection

The norm of a projected charge k column is a finite alternating
sum. The ratio uses the original unit brane norm. No unknown
overlap or unevaluated projection enters its right side.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset Submodule
open scoped InnerProductSpace ComplexConjugate Classical
variable {N k r : ℕ}

def term (N k r : ℕ) : ℝ :=
  ((N-k+1:ℕ).ascFactorial r:ℝ) / ((r.factorial:ℝ)*N^r)

def retained (N k : ℕ) := ∑ r ∈ range (k+1), (-1:ℝ)^r * term N k r

theorem as_choose (N k r : ℕ) :
    term N k r = ((N-k+r:ℕ).choose r:ℝ) / (N:ℝ)^r := by
  rw [term,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : (r.factorial:ℝ) ≠ 0)]

theorem split_weight (h : k ≤ N) (d : r ≤ k) :
    (N-k+1:ℕ).ascFactorial r * N.descFactorial (k-r) = N.descFactorial k := by
  rw [← Nat.add_descFactorial_eq_ascFactorial]
  simpa only [show k-(k-r) = r by omega,show N-(k-r) = N-k+r by omega] using
    Nat.descFactorial_mul_descFactorial (n := N) (Nat.sub_le k r)

theorem reverse_rises (r : ℕ) (x y : Table N) :
    ⟪signal N x,signal N ((rise N 1 ^ r) y)⟫_ℂ =
      ⟪signal N ((fall N 1 ^ r) x),signal N y⟫_ℂ := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,← inner_conj_symm,Sea.adjoint,inner_conj_symm,ih,
      pow_succ,Module.End.mul_apply]

theorem after_falls (h : k ≤ N) (d : r ≤ k) :
    let x := signal N ((fall N 1 ^ r) (columnTable N k h))
    ⟪x,x⟫_ℂ = ((N-k+1:ℕ).ascFactorial r:ℂ) * N.descFactorial k := by
  dsimp only
  rw [iterated_fall h d,map_smul,inner_smul_left,inner_smul_right,column_inner,
    map_natCast,← Nat.cast_mul,split_weight h d]

theorem total_overlap (h : k ≤ N) :
    ⟪signal N (columnTable N k h),signal N (eliminate N k (columnTable N k h))⟫_ℂ =
      (retained N k:ℂ) * N.descFactorial k := by
  rw [eliminate,LinearMap.sum_apply,map_sum,inner_sum,retained,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro r hr
  rw [LinearMap.smul_apply,Module.End.mul_apply,map_smul,inner_smul_right,reverse_rises,
    after_falls h (Nat.le_of_lt_succ (mem_range.mp hr)),coefficient,term]
  push_cast
  ring

variable [NeZero N]

theorem projected_norm (h : k ≤ N) :
    ‖remove N (signal N (columnTable N k h))‖^2 = retained N k * N.descFactorial k := by
  rw [remove,← re_inner_starProjection_eq_normSq,inner_starProjection_left_eq_right,
    projection (after_column h),total_overlap]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul]
  exact Complex.ofReal_re _

theorem basis_norm (h : k ≤ N) :
    ‖remove N (BosonLevels.basis (singleColumn N k h))‖^2 = retained N k := by
  have e := projected_norm h
  rw [← column_norm h,columnTable,signal_ket,map_smul,norm_smul,norm_smul,
    BosonLevels.orthonormal.1 _,mul_one,mul_pow,mul_comm (retained N k)] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (magnitude_ne _))) e

theorem survival (j : Slot N) (d : positiveCharge j) :
    ‖remove N (single j d)‖^2 = retained N j.val := by
  have e := basis_norm (Nat.le_of_lt_succ j.isLt)
  rw [singleColumn,dif_pos (show 0 < j.val from d)] at e
  exact e

end
end Theory.Giant.Sea
