import math.ResetCAR
import math.ResetStress

/-!
# Identifying the kernel of the occupation reset

Evaluate the CAR identity in the input state. The two single-leg
contractions are P applied to the normalized mode and its adjoint.
The mode and the contractions carry the same normalization.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def ladder : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

theorem concrete : Mode ladder := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ladder,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.vecMul,dotProduct]

end
end Theory.LocalReset
