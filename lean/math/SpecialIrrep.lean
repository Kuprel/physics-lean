import math.SpecialHaar

/-!
# Scalar commutant of the defining representation of SU(n)

Opposite phases on two coordinates force every off-diagonal entry
to vanish. Signed transpositions then identify every pair of diagonal
entries. Both kinds of test matrices have determinant exactly one.
-/
namespace Theory.SpecialColour
noncomputable section
set_option autoImplicit false
open Matrix Equiv
open scoped ComplexConjugate

variable {n : ℕ}

theorem diagonal_unitary (d : Fin n → ℂ) (h : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,← diagonal_one]
  congr 1
  ext i
  simp [Complex.mul_conj',h]

def axis (i : Fin n) (z : ℂ) : Mat n :=
  diagonal (fun j => if j = i then z else 1)

theorem det_axis (i : Fin n) (z : ℂ) : (axis i z).det = z := by
  simp [axis,det_diagonal]

theorem axis_unitary (i : Fin n) {z : ℂ} (a : ‖z‖ = 1) :
    axis i z ∈ unitaryGroup (Fin n) ℂ := by
  apply diagonal_unitary
  intro j
  split <;> simp [a]

def phaseTest (i j : Fin n) : SU n :=
  ⟨axis i Complex.I * axis j (-Complex.I), mem_specialUnitaryGroup_iff.mpr
    ⟨Submonoid.mul_mem _ (axis_unitary i Complex.norm_I) (axis_unitary j (by simp)),
     by rw [det_mul,det_axis,det_axis,mul_neg,Complex.I_mul_I,neg_neg]⟩⟩

theorem permutation_unitary (σ : Perm (Fin n)) :
    σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_permMatrix,
    ← permMatrix_mul,inv_mul_cancel,permMatrix_one]

def signedSwap (i j : Fin n) (h : i ≠ j) : SU n :=
  ⟨axis i (-1) * (Equiv.swap i j).permMatrix ℂ,mem_specialUnitaryGroup_iff.mpr
    ⟨Submonoid.mul_mem _ (axis_unitary i (by simp)) (permutation_unitary _),
     by simp [det_axis,Perm.sign_swap h]⟩⟩

theorem signed_entry {i j : Fin n} (h : i ≠ j) :
    standard n (signedSwap i j h) i j = -1 := by
  change (axis i (-1) * (Equiv.swap i j).permMatrix ℂ) i j = -1
  simp [axis,diagonal_mul,Perm.permMatrix,PEquiv.toMatrix]

variable (M : Mat n) (c : ∀ g : SU n, standard n g * M = M * standard n g)
include c

theorem off {i j : Fin n} (h : i ≠ j) : M i j = 0 := by
  have a := congrArg (fun A : Mat n => A i j) (c (phaseTest i j))
  change ((axis i Complex.I * axis j (-Complex.I))*M) i j =
    (M*(axis i Complex.I * axis j (-Complex.I))) i j at a
  simp only [axis,diagonal_mul_diagonal,diagonal_mul,mul_diagonal,ite_true,
    ite_eq_right h,ite_eq_right h.symm,one_mul,mul_one] at a
  apply mul_left_cancel₀ (show 2*Complex.I ≠ 0 by exact mul_ne_zero two_ne_zero Complex.I_ne_zero)
  linear_combination a

theorem diagonal_form : M = diagonal (fun i => M i i) := by
  ext i j
  by_cases h : i = j
  · simp [h]
  rw [off M c h,diagonal_apply_ne _ h]

theorem equal_diag (i j : Fin n) : M i i = M j j := by
  by_cases h : i = j
  · rw [h]
  have a := congrArg (fun A : Mat n => A i j) (c (signedSwap i j h))
  rw [diagonal_form M c] at a
  simp only [diagonal_mul,mul_diagonal,signed_entry h] at a
  linear_combination a

theorem irreducible (p : 0 < n) : ∃ z : ℂ, M = z • (1 : Mat n) := by
  let i : Fin n := ⟨0,p⟩
  refine ⟨M i i,?_⟩
  ext j k
  by_cases h : j = k
  · subst k
    simpa using equal_diag M c j i
  simp [off M c h,h]

end
end Theory.SpecialColour
