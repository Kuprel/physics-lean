import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Complex.Basic

/-!
# Removing a single orbital from a filled determinant

Work in N+1 one-particle levels. Contracting the determinant with
the N occupied columns leaves a functional on the last column.
The sum of the one-particle actions on the occupied columns gives
the full trace minus the action on the missing column.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Matrix Finset

abbrev Level (N : ℕ) := Fin (N+1)
abbrev Orbital (N : ℕ) := Level N → ℂ
abbrev Operator (N : ℕ) := Matrix (Level N) (Level N) ℂ
abbrev Hole (N : ℕ) := Module.Dual ℂ (Orbital N)

variable {N : ℕ}

def cofactor (B : Operator N) (i : Level N) : Hole N :=
  (LinearMap.proj i).comp B.cramer

def collective (A : Operator N) : Module.End ℂ (Hole N) where
  toFun v := trace A • v - v.comp A.mulVecLin
  map_add' v w := by ext x; simp; ring
  map_smul' c v := by ext x; simp; ring

theorem cofactor_apply (B : Operator N) (i : Level N) (x : Orbital N) :
    cofactor B i x = (B.updateCol i x).det := cramer_apply _ _ _

theorem cofactor_one (i : Level N) (x : Orbital N) : cofactor 1 i x = x i := by
  change cramer 1 x i = _
  rw [cramer_eq_adjugate_mulVec,adjugate_one,one_mulVec]

theorem collective_apply (A : Operator N) (v : Hole N) (x : Orbital N) :
    collective A v x = trace A * v x - v (A *ᵥ x) := rfl

def move (A B : Operator N) (j : Level N) :=
  (B.updateCol j (A *ᵥ B.col j)).det

theorem filled (A B : Operator N) :
    ∑ j, move A B j = trace A * B.det := by
  have t (j : Level N) : move A B j = (B.adjugate * (A * B)) j j := by
    rw [move,← cramer_apply,cramer_eq_adjugate_mulVec]
    rfl
  simp_rw [t]
  change trace (B.adjugate * (A * B)) = _
  rw [← Matrix.mul_assoc,trace_mul_cycle,mul_adjugate,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,smul_eq_mul,mul_comm]

theorem occupied (A B : Operator N) (i : Level N) :
    ∑ j ∈ univ.erase i, move A B j = collective A (cofactor B i) (B.col i) := by
  rw [collective_apply,cofactor_apply,cofactor_apply,eq_sub_iff_add_eq,
    show B.updateCol i (B.col i) = B from updateCol_eq_self _ _]
  have h := sum_erase_add univ (move A B) (mem_univ i)
  rw [filled] at h
  exact h

end
end Theory.Droplet.Vacancy
