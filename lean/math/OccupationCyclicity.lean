import math.TraceReconstruction

/-!
# Cyclicity from pointwise access to the occupation

Any family separating all matrix elements of the occupation field
generates a dense set of states from the vacuum. The argument works
on the orthogonal complement of its word states.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CyclicIsometry CyclicDictionary MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} [NeZero n] {I : Type*}

def Detects (A : I → MatrixSpace n → MatrixSpace n) : Prop :=
  ∀ x y, (∀ i, ⟪A i x,y⟫_ℂ = 0) → ∀ z, ⟪matrixOccupation n z x,y⟫_ℂ = 0

theorem moment_orthogonal {y : MatrixSpace n} (a : Letter n) (w : List (Letter n))
    (h : ∀ z, ⟪matrixOccupation n z (matrixState w),y⟫_ℂ = 0) :
    ⟪matrixState (a::w),y⟫_ℂ = 0 := by
  have e (z : ℂ) : ⟪y,momentVector a w z⟫_ℂ = 0 := by
    rw [momentVector, inner_smul_right, ← inner_conj_symm, h, map_zero, mul_zero]
  have q : ⟪y,∫ z, momentVector a w z⟫_ℂ = 0 := by
    rw [← integral_inner (momentVector_int a w)]
    simp only [e, integral_zero]
  rw [reconstruct, inner_smul_right] at q
  rw [← inner_conj_symm, (mul_eq_zero.mp q).resolve_left
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), map_zero]

theorem Detects.total {A : I → MatrixSpace n → MatrixSpace n} (d : Detects A)
    (h : Paired A id) : Total (word A (empty n)) := by
  intro y hy
  apply matrix_total
  intro w
  induction w generalizing y with
  | nil => exact hy []
  | cons a w ih =>
    apply moment_orthogonal a w
    apply d
    intro i
    rw [h i]
    apply ih
    intro r
    rw [← h i]
    exact hy (i::r)

theorem occupation_total (n : ℕ) [NeZero n] :
    Total (word (fun z v => matrixOccupation n z v) (empty n)) :=
  Detects.total (fun _ _ h => h) (fun z => (matrix_valid n z).positive.inner_left_eq_inner_right)

end
end Theory.MatrixOscillator
