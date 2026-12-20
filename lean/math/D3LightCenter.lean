import math.D3LightNorm

/-!
# Removing the trace coordinate from light operators

The collective derivative lowers a power trace by the ordinary
polynomial rule. The terminating center projection therefore gives
a finite alternating formula for the entire centered trace norm.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset MvPolynomial Submodule
open scoped InnerProductSpace
variable {N q r : ℕ}

theorem down_monomial (j : Fin N) (q : ℕ) :
    down N 1 (sea N * X j ^ (q+1)) = ((q+1:ℕ):ℂ) • (sea N * X j ^ q) := by
  induction q with
  | zero =>
    rw [pow_one,derivative_mul,(centered _).mp (sea_mem N).2]
    simp
  | succ q ih =>
    rw [pow_succ _ (q+1),← mul_assoc,derivative_mul,ih,smul_mul_assoc,mul_assoc,
      ← pow_succ,Nat.cast_succ (q+1),add_smul,one_smul]

theorem raw_step (N q : ℕ) :
    fall N 1 (rawTrace N (q+1)) = ((q+1:ℕ):ℂ) • rawTrace N q := by
  apply faithful
  rw [fall_formula,raw_expand,map_smul,raw_expand,mul_comm (power N (q+1)),mul_comm (power N q)]
  simp only [power,Finset.mul_sum,map_sum,down_monomial,Finset.smul_sum]

theorem raw_iter (N : ℕ) (h : r ≤ q) :
    (fall N 1 ^ r) (rawTrace N q) =
      (q.descFactorial r:ℂ) • rawTrace N (q-r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : fall N 1 (rawTrace N (q-r)) = ((q-r:ℕ):ℂ) • rawTrace N (q-(r+1)) := by
      simpa only [show q-(r+1)+1 = q-r by omega] using raw_step N (q-(r+1))
    rw [pow_succ',Module.End.mul_apply,ih (by omega),map_smul,e,smul_smul,
      Nat.descFactorial_succ,Nat.cast_mul,mul_comm]

theorem raw_after (N q : ℕ) : (fall N 1 ^ (q+1)) (rawTrace N q) = 0 := by
  rw [pow_succ',Module.End.mul_apply,raw_iter N le_rfl,map_smul,Nat.sub_self]
  have e : fall N 1 (rawTrace N 0) = 0 := by
    apply faithful
    rw [fall_formula,raw_expand,map_zero,power,Finset.sum_mul,map_sum]
    simp only [pow_zero,one_mul,(centered _).mp (sea_mem N).2,sum_const_zero]
  rw [e,smul_zero]

def lightWeight (N q : ℕ) : ℝ :=
  ∑ r ∈ range (q+1), (-1:ℝ)^r / ((r.factorial:ℝ) * N^r) *
    (q.descFactorial r:ℝ)^2 * bare N (q-r)

theorem raw_projection (N q : ℕ) :
    ⟪signal N (rawTrace N q),signal N (eliminate N q (rawTrace N q))⟫_ℂ = lightWeight N q := by
  rw [eliminate,LinearMap.sum_apply,map_sum,inner_sum,lightWeight,Complex.ofReal_sum]
  apply sum_congr rfl
  intro r hr
  rw [LinearMap.smul_apply,Module.End.mul_apply,map_smul,inner_smul_right,reverse_rises,
    raw_iter N (Nat.le_of_lt_succ (mem_range.mp hr)),map_smul,inner_smul_left,
    inner_smul_right,bare_norm,map_natCast,Sea.coefficient]
  push_cast
  ring

def light (N q : ℕ) [NeZero N] := matrixVector N ⟨matrixPower N q,power_mem q⟩

variable [NeZero N]

theorem light_image (N q : ℕ) [NeZero N] :
    transform N (Sea.remove N (signal N (rawTrace N q))) = light N q := by
  apply subtract (class_trace N q)
  rw [raw_expand,radial,restrict_trace]
  rfl

theorem light_norm (N q : ℕ) [NeZero N] : ‖light N q‖^2 = lightWeight N q := by
  rw [← light_image,LinearIsometryEquiv.norm_map,Sea.remove,← re_inner_starProjection_eq_normSq,
    inner_starProjection_left_eq_right,projection (raw_after N q),raw_projection]
  exact Complex.ofReal_re _

end
end Theory.Giant.Sea
