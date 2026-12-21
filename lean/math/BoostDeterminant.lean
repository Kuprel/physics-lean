import math.BoostAxis

/-!
# Proper orientation for the one-axis boost

Only the time and first spatial coordinates contribute a nontrivial
block to the determinant.
-/
namespace Theory.BoostAxis
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

def matrix (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![cosh s, 0, 0, sinh s;
     0, 1, 0, 0;
     0, 0, 1, 0;
     sinh s, 0, 0, cosh s]

theorem to_matrix (s : ℝ) :
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    LinearMap.toMatrix b b (B s).toLinearMap = matrix s := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change B s ((EuclideanSpace.basisFun (Fin 4) ℝ) j) i = matrix s i j
  rw [EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp [first,second,third,last,matrix]

theorem lower (s : ℝ) :
    (matrix s).submatrix Fin.succ (0 : Fin 4).succAbove =
       !![1,0,0;0,1,0;0,0,cosh s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem corner (s : ℝ) :
    (matrix s).submatrix Fin.succ (3 : Fin 4).succAbove =
       !![0,1,0;0,0,1;sinh s,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det (s : ℝ) : LinearMap.det (B s).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,to_matrix s,
    Matrix.det_succ_row_zero,Fin.sum_univ_four,lower,corner]
  rw [show matrix s 0 1 = 0 by rfl,show matrix s 0 2 = 0 by rfl]
  simp only [mul_zero,zero_mul,add_zero,Matrix.det_fin_three]
  change (-1:ℝ)^0 * cosh s *
    (1*1*cosh s - 1*0*0 - 0*0*cosh s + 0*0*0 + 0*0*0 - 0*1*0) +
    (-1:ℝ)^3 * sinh s * (0*0*0 - 0*1*0 - 1*0*0 + 1*1*sinh s + 0*0*0 - 0*0*sinh s) = 1
  linarith only [Real.cosh_sq_sub_sinh_sq s]

end
end Theory.BoostAxis
