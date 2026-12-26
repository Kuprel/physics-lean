import math.TruncatedTower
import math.ShiftGraph

/-!
# All occupation amplitudes of the quadratic trace

The weighted forward and backward steps are specified directly on
the tower. On the matrix side they agree with multiplication and
differentiation of polynomial representatives of the basis vectors.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis BosonLevels OccupationShift
open scoped InnerProductSpace
variable {n p : ℕ}

def weights (h : 2 ≤ n) : Shift (Counts n) where
  push := next h
  inj _ _ e := add_right_cancel e
  rate := rate h

variable [NeZero n]

def representative (h : 2 ≤ n) (a : Counts n) : singlets n :=
  read n (charge a) ((blocks h (charge a)).basis ⟨a,rfl⟩)

theorem rep_block (h : 2 ≤ n) (a : Shell n p) :
    representative h a.val = read n p ((blocks h p).basis a) := by
  rcases a with ⟨a,rfl⟩
  rfl

theorem rep_vector (h : 2 ≤ n) (a : Counts n) :
    matrixVector n (representative h a) = vector a := by
  rw [representative,restore_read,vector,aligned,dite_eq_left h]

theorem rep_basis (h : 2 ≤ n) (a : Counts n) :
    matrixVector n (representative h a) = fromTower n (basis a) := by
  rw [on_counts,rep_vector]

theorem multiply_rep (h : 2 ≤ n) (a : Counts n) :
    multiply n (representative h a) = (rate h a : ℂ) • representative h (next h a) := by
  let i : Shell n (charge a) := ⟨a,rfl⟩
  change multiply n (representative h i.val) =
    (rate h i.val : ℂ) • representative h (advance h i).val
  rw [rep_block h i,rep_block h (advance h i),← read_create,advanced h,map_smul]

theorem lower_next (h : 2 ≤ n) (a : Counts n) :
    lowerPair h (representative h (next h a)) = (rate h a : ℂ) • representative h a := by
  let i : Shell n (charge a) := ⟨a,rfl⟩
  change lowerPair h (representative h (advance h i).val) =
    (rate h i.val : ℂ) • representative h i.val
  rw [rep_block h i,rep_block h (advance h i),← read_destroy,bridge h _ i,lower_identity,map_smul]

theorem lower_missing (h : 2 ≤ n) (a : Counts n) (ha : a ∉ Set.range (next h)) :
    lowerPair h (representative h a) = 0 := by
  apply matrix_injective n
  rw [map_zero]
  apply total_vectors
  intro i
  rw [← rep_vector h i,← adjoint_poly h,multiply_rep,map_smul,rep_vector,rep_vector,
    inner_smul_left,orthonormal_vectors.2 (show next h i ≠ a from fun eq => ha ⟨i,eq⟩),mul_zero]

end
end Theory.MatrixOscillator.PairMode
