import math.HeightMoment

/-!
# Remove all center excitations against any centered test vector
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open MatrixOscillator.Slater
variable {N : ℕ}

def test (p : relative N) (j : ℕ) (x : Table N) :=
  ⟪embed (orbital p),embed (jet N j (liftPlane N x))⟫_ℂ

theorem quiet (p : relative N) (f : MatrixOscillator.Poly (Fin N)) :
    ⟪embed (orbital p),embed (power N 1 * f)⟫_ℂ = 0 := by
  have h : down N 1 (orbital p) = 0 := by
    rw [orbital,map_smul,(Slater.centered _).mp p.property.2,smul_zero]
  rw [← inner_conj_symm,Slater.adjoint,h,map_zero,inner_zero_right,map_zero]

theorem vanish (p : relative N) (x : Table N) : test p 0 x = 0 := by
  rw [test,base,quiet]

theorem reduce (p : relative N) (j : ℕ) (x : Table N) :
    test p (j+1) (rise N 1 x) = ((j:ℂ)+1) * test p j x := by
  have a : liftPlane N (rise N 1 x) = power N 1 * liftPlane N x := by
    rw [liftPlane,LinearMap.smul_apply,LinearMap.smul_apply,rise_formula,mul_smul_comm]
  rw [test,test,a,through_trace,map_add,inner_add_right,quiet,zero_add,map_smul,inner_smul_right]

theorem reduce_all (p : relative N) (j r : ℕ) (x : Table N) :
    test p j ((rise N 1 ^ r) x) = (j.descFactorial r:ℂ) * test p (j-r) x := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    cases j with
    | zero => simp [vanish]
    | succ j =>
      rw [pow_succ',Module.End.mul_apply,reduce,ih,Nat.succ_descFactorial_succ,
        Nat.cast_mul,Nat.cast_succ,Nat.succ_sub_succ_eq_sub,mul_assoc]

theorem discard (p : relative N) {q r : ℕ} (b : q < r) (x : Table N) :
    test p (q+1) ((rise N 1 ^ r) x) = 0 := by
  rw [reduce_all,Nat.sub_eq_zero_of_le b,vanish,mul_zero]

variable [NeZero N]

theorem overlap (p : relative N) {k : ℕ} (h : k ≤ N) :
    ⟪embed (orbital p),embed (liftPlane N (columnTable N k h))⟫_ℂ =
      ⟪particleVector N p,giant N k h⟫_ℂ := by
  let w := (solve N).symm p
  have f : orbital p = liftPlane N w.val := by
    change orbital p = orbital (solve N w)
    rw [show solve N w = p from (solve N).apply_symm_apply _]
  have a := (Submodule.mem_orthogonal _ _).mp (projection_orthogonal (columnTable N k h) k)
    _ ((exact_on_finite w.val).mpr w.property)
  rw [inner_sub_right,sub_eq_zero] at a
  have c : ⟪embed (orbital p),embed (orbital (solve N (physical N k h)))⟫_ℂ =
      ⟪particleVector N p,giant N k h⟫_ℂ := by
    rw [orbital_embed,orbital_embed]
    rfl
  refine Eq.trans ?_ c
  rw [f,plane_gram,← a,← plane_gram]
  rfl

open Finset

omit [NeZero N] in
theorem passthrough (p : relative N) (x : Table N) (q k : ℕ) (d : q ≤ k) :
    test p (q+1) (eliminate N k x) =
      ∑ r ∈ range (q+1), coefficient N r * ((q+1).descFactorial r:ℂ) *
        test p (q-r+1) ((fall N 1 ^ r) x) := by
  have e : test p (q+1) (eliminate N k x) =
      ∑ r ∈ range (k+1), coefficient N r *
        test p (q+1) ((rise N 1 ^ r) ((fall N 1 ^ r) x)) := by
    simp only [test,eliminate,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,
      map_sum,map_smul,inner_sum,inner_smul_right]
  rw [e]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega : q+1 ≤ k+1)) ?_ ?_
  · intro r hr
    have a := (mem_sdiff.mp hr).2
    rw [discard p (by simp at a; omega),mul_zero]
  intro r hr
  have a := mem_range.mp hr
  rw [reduce_all,show q+1-r = q-r+1 by omega,mul_assoc]

theorem combine (N q r : ℕ) [NeZero N] :
    coefficient N r * ((q+1).descFactorial r:ℂ) =
      ((q+1).choose r:ℂ) * (-(N:ℂ)⁻¹)^r := by
  have x : (r.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have a : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [coefficient,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    show -(N:ℂ)⁻¹ = (-1)*(N:ℂ)⁻¹ by ring,mul_pow,inv_pow]
  field_simp

end
end Theory.Giant.Sea.Height
