import math.HusimiVectorBound

/-!
# Recovering trace creation and annihilation as vector integrals

The integral acts on a polynomial word state. It is a norm-convergent
vector integral even though the trace operators are unbounded. No
global operator-norm integrability is used.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MeasureTheory DenseEffect
open Real (pi)
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

def momentWeight (a : Letter n) (z : ℂ) :=
  if a.2 then z^(order a) else conj z^(order a)

theorem weight_cont (a : Letter n) : Continuous (momentWeight a) := by
  unfold momentWeight
  split <;> fun_prop

theorem weight_norm (a : Letter n) (z : ℂ) : ‖momentWeight a z‖ = ‖z‖^(order a) := by
  unfold momentWeight
  split <;> simp

variable [NeZero n]

def momentVector (a : Letter n) (w : List (Letter n)) (z : ℂ) :=
  momentWeight a z • matrixOccupation n z (matrixState w)

theorem momentVector_int (a : Letter n) (w : List (Letter n)) :
    Integrable (momentVector a w) := by
  let p := orbital ⟨particleWord w,particleWord_mem w⟩
  have c : Continuous (momentVector a w) :=
    (weight_cont a).smul ((continuous_matrix n).clm_apply continuous_const)
  refine Husimi.vector_int (p := p) c (order a * 2) fun z => ?_
  have h : ⟪matrixState w,matrixOccupation n z (matrixState w)⟫_ℂ = ↑(Husimi.density p z) :=
    (occupation_word w w z).trans (Husimi.self _ _)
  rw [momentVector, norm_smul, weight_norm, mul_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left
    (second_moment (matrix_valid n z).positive (matrix_valid n z).contraction h) (sq_nonneg _)

theorem momentVector_pair (a : Letter n) (l r : List (Letter n)) :
    (∫ z, ⟪matrixState l,momentVector a r z⟫_ℂ) =
      (pi:ℂ) * ⟪matrixState l,matrixState (a::r)⟫_ℂ := by
  simp only [momentVector, inner_smul_right, occupation_word]
  rcases a with ⟨i,_|_⟩
  · have h := bulk_lower l r i
    rw [bulk_boundary] at h
    exact h
  · exact transition_trace l r i

theorem reconstruct (a : Letter n) (w : List (Letter n)) :
    (∫ z, momentVector a w z) = (pi:ℂ) • matrixState (a::w) := by
  apply sub_eq_zero.mp
  apply matrix_total
  intro l
  rw [inner_sub_right, ← integral_inner (momentVector_int a w), momentVector_pair,
    inner_smul_right, sub_self]

end
end Theory.MatrixOscillator
