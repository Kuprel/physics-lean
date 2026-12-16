import FromAxioms.HallAlgebra

/-!
# The derivative of a determinant along a matrix path

At the identity, every nonidentity permutation has at least two
off-diagonal entries. Its Leibniz term vanishes to first order.
Translation gives Jacobi's formula at every invertible matrix.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

theorem moves_two {σ : Equiv.Perm (Fin n)} (h : σ ≠ 1) (i : Fin n) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! hz
  apply h
  ext j : 1
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (hz (σ i) hn))
  · exact hz j hj

theorem diagonal_part (X : M n) :
    (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, (1 : M n) (σ j) j) • X (σ i) i) = trace X := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [trace,Matrix.one_apply,Equiv.Perm.one_apply]
  · intro σ _ hn
    have hz (i : Fin n) : (∏ j ∈ Finset.univ.erase i, (1 : M n) (σ j) j) = 0 := by
      obtain ⟨j,hj,hm⟩ := moves_two hn i
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) (by simp [hm])
    simp [hz]

theorem det_identity {F : ℝ → M n} {X : M n} {s : ℝ} (h : HasDerivAt F X s)
    (he : F s = 1) : HasDerivAt (fun t => det (F t)) (trace X) s := by
  have hd (i j) : HasDerivAt (fun t => F t i j) (X i j) s :=
    ((entryLinearMap ℝ ℂ i j : M n →ₗ[ℝ] ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s h
  have hp (σ : Equiv.Perm (Fin n)) := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun i t => F t (σ i) i) (f' := fun i => X (σ i) i) (fun i _ => hd (σ i) i)
  simp only [he] at hp
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun σ _ => (hp σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ))
  simpa only [Finset.prod_apply,diagonal_part,det_apply'] using! hs

theorem jacobi {F : ℝ → M n} {X V : M n} {s : ℝ} (h : HasDerivAt F X s)
    (hV : V * F s = 1) : HasDerivAt (fun t => det (F t)) (det (F s) * trace (V * X)) s := by
  have hd := (det_identity (h.const_mul V) hV).const_mul (det (F s))
  have he : det (F s) * det V = 1 := by rw [mul_comm,← det_mul,hV,det_one]
  simpa only [det_mul,← mul_assoc,he,one_mul] using! hd


end
end FromAxioms.Hall
