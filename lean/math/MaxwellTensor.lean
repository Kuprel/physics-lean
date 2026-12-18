import math.MaxwellMomentum
import math.Maxwell
import math.LightSheets

/-!
# The same electromagnetic stress in three and four dimensions

With metric (−,+,+,+), the temporal row of the covariant stress is
the energy and the negative of the Poynting vector. The lower block
is the momentum flux used in the local and integrated force laws.
These identities apply pointwise, even without the field equations.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting LightSheets Horizon Matrix

def square (E : Field) (x : Event) : ℝ := ∑ i, E i x ^ 2

def fieldForm (E B : Field) (x : Event) : Form :=
  !![0, E 0 x, E 1 x, E 2 x;
    -E 0 x, 0, -B 2 x, B 1 x;
    -E 1 x, B 2 x, 0, -B 0 x;
    -E 2 x, -B 1 x, B 0 x, 0]

def tensor (E B : Field) (x : Event) : Form := Matrix.of fun a b =>
  Fin.cases (Fin.cases (energy 1 1 E B x) (fun k => -flow 1 E B k x) b)
    (fun i => Fin.cases (-flow 1 E B i x) (fun k => stress E B i k x) b) a

variable (E B : Field) (x : Event)

theorem tensor_energy : tensor E B x 0 0 = energy 1 1 E B x := rfl

theorem tensor_flow (i : Fin 3) : tensor E B x 0 i.succ = -flow 1 E B i x := rfl

theorem tensor_stress (i k : Fin 3) :
    tensor E B x i.succ k.succ = stress E B i k x := rfl

theorem tensor_symm : (tensor E B x)ᵀ = tensor E B x := by
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases
  · rfl
  · rfl
  · rfl
  · rw [transpose_apply,tensor_stress,tensor_stress,stress_symm]

theorem field_skew : (fieldForm E B x)ᵀ = -fieldForm E B x := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [fieldForm]

set_option maxHeartbeats 600000 in
theorem field_invariant :
    Maxwell.invariant eta (fieldForm E B x) = 2 * (square B x - square E x) := by
  simp [Maxwell.invariant,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,eta,
    fieldForm,square,Fin.sum_univ_three]
  ring

theorem tensor_matrix : tensor E B x =
    !![energy 1 1 E B x, -flow 1 E B 0 x, -flow 1 E B 1 x, -flow 1 E B 2 x;
      -flow 1 E B 0 x, stress E B 0 0 x, stress E B 0 1 x, stress E B 0 2 x;
      -flow 1 E B 1 x, stress E B 1 0 x, stress E B 1 1 x, stress E B 1 2 x;
      -flow 1 E B 2 x, stress E B 2 0 x, stress E B 2 1 x, stress E B 2 2 x] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

set_option maxHeartbeats 1500000 in
/-- Identify the momentum law's flux with the tensor from metric variation. -/
theorem tensor_eq : tensor E B x = Maxwell.stress eta eta (fieldForm E B x) := by
  ext i k
  rw [tensor_matrix,Maxwell.stress_apply,field_invariant]
  fin_cases i <;> fin_cases k <;>
    simp [eta,fieldForm,Fin.sum_univ_four,stress,energy,flow,
      square,Fin.sum_univ_three,show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;> ring

theorem tensor_trace : ∑ i, ∑ k, eta i k * tensor E B x i k = 0 := by
  rw [tensor_eq]
  apply Maxwell.stress_traceless_in_four_dimensions
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [eta]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [eta,Matrix.mul_apply,Fin.sum_univ_four]

theorem energy_nonneg : 0 ≤ energy 1 1 E B x := by
  unfold energy
  exact Finset.sum_nonneg fun i _ => by positivity

/-- The energy–momentum norm is a sum of the squares of the two field invariants. -/
theorem rest_identity :
    energy 1 1 E B x ^ 2 - square (flow 1 E B) x =
      ((square B x - square E x) / 2)^2 + work E B x ^ 2 := by
  norm_num [energy,flow,square,work,Fin.sum_univ_three,
    show (1:Fin 3)+1=2 from rfl,show (2:Fin 3)+1=0 from rfl,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  ring

theorem flux_bound : square (flow 1 E B) x ≤ energy 1 1 E B x ^ 2 :=
  sub_nonneg.mp ((rest_identity E B x).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem null_iff :
    square (flow 1 E B) x = energy 1 1 E B x ^ 2 ↔
      square E x = square B x ∧ work E B x = 0 := by
  rw [eq_comm,← sub_eq_zero,rest_identity]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (work E B x), sq_nonneg (square E x - square B x)]
  · rintro ⟨e,b⟩
    simp [e,b]

end
end Theory.Electrodynamics
