import math.SlaterDifferential

/-!
# Orthogonality and exact norms of the Slater alternants

Different unordered sets of levels have disjoint monomial supports.
For distinct occupied levels the norm squared is the number of row
permutations times the product of the level factorials.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset CompletedFock
open scoped InnerProductSpace

variable {n : ℕ}

def index (s : Levels n) (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (s ∘ σ.symm)

theorem at_index (s : Levels n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    index s σ i = s (σ.symm i) := by simp [index]

theorem as_monomial (s : Levels n) (σ : Equiv.Perm (Fin n)) :
    product s σ = monomial (index s σ) (1:ℂ) := by
  rw [product,← Equiv.prod_comp σ.symm]
  simp only [Equiv.apply_symm_apply]
  rw [prod_X_pow (fun i => s (σ.symm i))]
  congr 2
  ext i
  simp [Finsupp.indicator,at_index]

def unsigned (s : Levels n) : ℝ := ∏ j, ((s j).factorial:ℝ)

theorem row_norm (s : Levels n) (σ : Equiv.Perm (Fin n)) :
    ⟪embed (product s σ),embed (product s σ)⟫_ℂ = unsigned s := by
  have h : weight (index s σ) = unsigned s := by
    simp only [weight,at_index,unsigned]
    exact Equiv.prod_comp σ.symm (fun j => ((s j).factorial:ℝ))
  rw [as_monomial,against_monomial,coeff_monomial,h]
  simp

theorem row_zero {s t : Levels n} {σ τ : Equiv.Perm (Fin n)}
    (h : index s σ ≠ index t τ) :
    ⟪embed (σ.sign • product s σ),embed (τ.sign • product t τ)⟫_ℂ = 0 := by
  have e : ⟪embed (product s σ),embed (product t τ)⟫_ℂ = 0 := by
    rw [as_monomial,as_monomial,against_monomial]
    simp [coeff_monomial,Ne.symm h]
  rcases Int.units_eq_one_or σ.sign with a|a <;>
    rcases Int.units_eq_one_or τ.sign with b|b <;> simp [a,b,e,Units.smul_def]

theorem det_norm {s : Levels n} (hs : Function.Injective s) :
    ⟪embed (det s),embed (det s)⟫_ℂ = (n.factorial:ℂ) * (unsigned s : ℂ) := by
  rw [expansion,map_sum,sum_inner]
  have row (σ : Equiv.Perm (Fin n)) :
      ⟪embed (σ.sign • product s σ), ∑ τ : Equiv.Perm (Fin n), embed (τ.sign • product s τ)⟫_ℂ =
        (unsigned s:ℂ) := by
    rw [inner_sum,sum_eq_single_of_mem σ (mem_univ _)]
    · rcases Int.units_eq_one_or σ.sign with a|a <;> simpa [a,Units.smul_def] using row_norm s σ
    · intro τ _ hτ
      apply row_zero
      intro he
      apply hτ
      suffices τ.symm = σ.symm from congrArg Equiv.symm this
      apply Equiv.ext
      intro i
      apply hs
      simpa only [at_index] using congrArg (fun d : Fin n →₀ ℕ => d i) he.symm
  simp only [row,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem disjoint {s t : Levels n} {j : Fin n} (h : ∀ i, s i ≠ t j) :
    ⟪embed (det s),embed (det t)⟫_ℂ = 0 := by
  rw [expansion,expansion,map_sum,map_sum,sum_inner]
  refine sum_eq_zero fun σ _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun τ _ => row_zero fun eq => ?_
  apply h (σ.symm (τ j))
  simpa only [at_index,Equiv.symm_apply_apply] using congrArg (fun d : Fin n →₀ ℕ => d (τ j)) eq

theorem excited_orthogonal {p : ℕ} (hp : 0 < p) {i j : Fin n} (h : i ≠ j) :
    ⟪embed (excited p i),embed (excited p j)⟫_ℂ = 0 := by
  apply disjoint (j := i)
  intro u
  rw [other p h]
  by_cases e : u = i
  · subst u; rw [same]; omega
  · rw [other p e]
    exact fun k => e (Fin.ext k)

theorem sea_norm (n : ℕ) :
    ⟪embed (sea n),embed (sea n)⟫_ℂ = (n.factorial:ℂ) * (unsigned (base n) : ℂ) := by
  rw [← ground_det]
  exact det_norm Fin.val_injective

end
end Theory.MatrixOscillator.Slater
