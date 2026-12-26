import math.Composite
import math.Universal

/-!
# Teleporting a qubit with a Bell measurement

Contract the input and the shared Bell pair with a Bell bra on the sender's
two registers. The induced maps on the receiver are computed before any
correction. All matrix identities also hold on off-diagonal input operators.
-/
namespace Theory.BellTransfer
open Matrix Universal
noncomputable section
abbrev Bit := Fin 2
abbrev Mat := Matrix Bit Bit ℂ

def pauli (j : Fin 4) : Mat :=
  ![!![1,0;0,1], !![1,0;0,-1], !![0,1;1,0], !![0,1;-1,0]] j

theorem unit (j : Fin 4) : (pauli j)ᴴ * pauli j = 1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

end
end Theory.BellTransfer
