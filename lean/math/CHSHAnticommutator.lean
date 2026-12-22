import math.CHSHDeficit

/-!
# Approximate anticommutation on the tested vector
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H}

def anti (A : Side H) (v : H) := A.Z (A.X v) + A.X (A.Z v)

theorem sum_four {E : Type*} [SeminormedAddCommGroup E] (a b d e : E) :
    ‖a+b+d+e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ :=
  (norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

end
end Theory.Rigidity
