import math.SeaDualNorm

/-!
# The finite-rank two-point coefficient

Telescoping the occupied orbitals gives the reciprocal difference
of two rising factorials in Aprile et al., arXiv:2007.09395, eq. (60).
The oscillator has unit contraction.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Finset
variable {n p : ℕ}

theorem orbital_range (n p : ℕ) : mass n p = ∑ j ∈ Ico (n-p) n, ratio p j := by
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have := (mem_filter.mp hj).2
    exact mem_Ico.mpr ⟨by omega,j.isLt⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    exact ⟨⟨j,b⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,rfl⟩
  · exact fun _ _ => rfl

theorem ratio_step (j : ℕ) (hp : 0 < p) :
    (1 - (p:ℝ)) * ratio p j = ratio (p-1) (j+1) - ratio (p-1) j := by
  unfold ratio
  rw [show j+1+(p-1) = j+p by omega, Nat.factorial_succ j,
    show j+p = (j+(p-1))+1 by omega, Nat.factorial_succ (j+(p-1))]
  push_cast [Nat.cast_sub hp]
  rw [show (j:ℝ)+((p:ℝ)-1)+1 = j+p by ring]
  have h : (0:ℝ) < p := by exact_mod_cast hp
  field_simp
  ring

theorem telescope (n : ℕ) (hp : 0 < p) :
    ((p:ℝ) - 1) * mass n p = ratio (p-1) (n-p) - ratio (p-1) n := by
  have h : (1-(p:ℝ)) * mass n p = ratio (p-1) n - ratio (p-1) (n-p) := by
    rw [orbital_range,mul_sum]
    simp_rw [fun j => ratio_step j hp]
    rw [sum_Ico_eq_sub _ (Nat.sub_le _ _),sum_range_sub,sum_range_sub]
    abel
  rw [← neg_sub 1,neg_mul,h,neg_sub]

theorem ratio_rising (p j : ℕ) : ratio p j = ((j+1).ascFactorial p : ℝ)⁻¹ := by
  rw [ratio,← Nat.factorial_mul_ascFactorial,Nat.cast_mul,div_mul_eq_div_div,
    div_self (by positivity),one_div]

def twoPoint (n p : ℕ) : ℝ :=
  if p ≤ n then (p:ℝ)^2 * (p-1 : ℝ) /
    ((((n-p+1).ascFactorial (p-1) : ℕ) : ℝ)⁻¹ - (((n+1).ascFactorial (p-1) : ℕ) : ℝ)⁻¹) else 0

theorem twoPoint_eq (hn : p ≤ n) (hp : 1 < p) : twoPoint n p = (p:ℝ)^2 / mass n p := by
  have h : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  rw [twoPoint,ite_eq_left hn,← ratio_rising,← ratio_rising,← telescope n (by omega),
    mul_comm ((p:ℝ)-1),mul_div_mul_right _ _ h]

theorem twoPoint_pos (hn : p ≤ n) (hp : 1 < p) : 0 < twoPoint n p := by
  rw [twoPoint_eq hn hp]
  exact div_pos (pow_pos (by positivity) _) (mass_pos (by omega) (by omega))

end
end Theory.MatrixOscillator.Slater
