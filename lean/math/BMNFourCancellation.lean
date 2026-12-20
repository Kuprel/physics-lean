import math.BMNFourResidual
import math.BMNFourDiagonal

/-!
# The basis parameter cancels and the dressing coefficient survives
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix Real
variable {J n : ℕ}

theorem diagonal_cancel (β δ p k : ℝ) :
    narrow 0 p k*(2*k*p) + wide 0 p k*(2*k*p^2) + edgeSize p k/8*(2*k*p^3) +
      nextSize 0 p k*(-1/4*(2*k*p^3)-8*(2*k*p)) + diagonalTerm β δ p k =
      -β*k^2*p^3/4 := by
  unfold diagonalTerm mix contactPoly narrow wide nextSize foldTrace offset bulkRate edgeSize
  ring

theorem wave_zero (J : ℕ) (p x : ℝ) : wave J 0 p x = standing J x := by
  simp [wave,near,weight]

theorem residual_dot (hJ : 3 ≤ J) (n : ℕ) (β δ : ℝ) :
    let x := angle J n
    let u := standing J x
    u ⬝ᵥ residual J β δ 0 (eigen x) x = -β*front J x^2*eigen x^3/4 := by
  dsimp only
  obtain ⟨h,k,l⟩ := step_dot (by omega : 2 ≤ J) n
  rw [residual,wave_zero,zero_smul,add_zero,second_on_step hJ,
    show near J 0 (eigen (angle J n)) (angle J n) = standing J (angle J n) by
      simp [near,weight]]
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,h,k,l,
    matrix_element hJ,lead]
  linear_combination diagonal_cancel β δ (eigen (angle J n)) (front J (angle J n))

theorem norm_sq (hn : 0 < n) (h : 2*n ≤ J) :
    standing J (angle J n) ⬝ᵥ standing J (angle J n) = ((J:ℝ)+1)/2 := by
  have a := Comparison.cosine_norm h
  rw [Comparison.cosine_eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,← pow_mul,mul_comm n,pow_mul] at a
  simpa [Modes.multiplicity,hn.ne'] using a

theorem front_sq (J n : ℕ) : front J (angle J n)^2 = cos (angle J n)^2 := by
  rw [front,boundary_value,nodes,cos_nat_mul_pi,mul_pow,← pow_mul,mul_comm n,pow_mul]
  simp

theorem energy_coefficient (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) (β δ : ℝ) :
    let x := angle J n
    let u := standing J x
    factor J^4*((u ⬝ᵥ residual J β δ 0 (eigen x) x)/(u ⬝ᵥ u)) =
      -β*factor J*penalty J n := by
  dsimp only
  rw [residual_dot hJ,front_sq,norm_sq hn h,penalty,← Comparison.factor_eigen]
  field_simp
  ring

end
end Theory.PlaneWave.FourLoop
