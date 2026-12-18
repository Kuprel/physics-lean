import math.TakagiSimple

/-!
# Self-conjugate eigenfields of the doubled mass operator
-/
namespace Theory.Majorana
noncomputable section
open Matrix YukawaSpectrum MassRephasing
open scoped ComplexConjugate

variable {n : ℕ}

abbrev Field (n : ℕ) := Fin n ⊕ Fin n → ℂ

/-- Charge conjugation exchanges the two summands and conjugates
the coefficients of the field. -/
def conjugate (x : Field n) : Field n :=
  Sum.elim (fun i => star (x (.inr i))) (fun i => star (x (.inl i)))

theorem involution (x : Field n) : conjugate (conjugate x) = x := by
  ext i
  cases i <;> simp [conjugate]

theorem antilinear (a : ℂ) (x y : Field n) :
    conjugate (a • x + y) = star a • conjugate x + conjugate y := by
  ext i
  cases i <;> simp [conjugate]

def doubled (M : Mat n) := fromBlocks 0 Mᴴ M 0

theorem hermitian (M : Mat n) : (doubled M).IsHermitian := by
  unfold IsHermitian doubled
  simp [fromBlocks_conjTranspose]

def mode (U : Mat n) (i : Fin n) : Field n :=
  Sum.elim (U.col i) (star (U.col i))

theorem fixed (U : Mat n) (i : Fin n) : conjugate (mode U i) = mode U i := by
  ext j
  cases j <;> simp [mode, conjugate]

theorem independent {U : Mat n} (hu : Uᴴ * U = 1) :
    LinearIndependent ℂ (mode U) := by
  let P : Field n →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i => x (.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp P
  have h := (Matrix.isUnit_iff_isUnit_det U).mpr
    (isUnit_iff_ne_zero.mpr (det_ne_zero_of_left_inverse hu))
  exact linearIndependent_cols_of_isUnit h

theorem column {A B C : Mat n} {d : Fin n → ℂ}
    (h : A * B = C * diagonal d) (i : Fin n) :
    A *ᵥ B.col i = d i • C.col i := by
  funext j
  have e := congrArg (fun M : Mat n => M j i) h
  simp only [mul_diagonal] at e
  exact e.trans (mul_comm _ _)

theorem eigenfield {U M : Mat n} (hu : Uᴴ * U = 1)
    (hd : Uᵀ * M * U = diagonal (fun i => (singular M i : ℂ))) (i : Fin n) :
    doubled M *ᵥ mode U i = (singular M i : ℂ) • mode U i := by
  obtain ⟨e,f⟩ := coupled hu hd
  have hc : (Uᵀᴴ).col i = star (U.col i) := rfl
  have he := column e i
  have hf := column f i
  rw [hc] at he hf
  simp only [mode, doubled, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, add_zero, he, hf]
  funext j
  cases j <;> rfl
theorem modes {M : Mat n} (hm : M.det ≠ 0) (h : Mᵀ = M)
    (hs : Function.Injective (singular M)) :
    ∃ U : Mat n, Uᴴ * U = 1 ∧
      Uᵀ * M * U = diagonal (fun i => (singular M i : ℂ)) ∧
      LinearIndependent ℂ (mode U) ∧ ∀ i, 0 < singular M i ∧
        conjugate (mode U i) = mode U i ∧
        doubled M *ᵥ mode U i = (singular M i : ℂ) • mode U i := by
  obtain ⟨U,hu,hd⟩ := takagi h hs
  exact ⟨U,hu,hd,independent hu,fun i => ⟨positive hm i,fixed U i,eigenfield hu hd i⟩⟩


end
end Theory.Majorana
