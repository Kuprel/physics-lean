import math.EuclideanWordHurwitz

/-!
# Branched covers of the torus: alternating polynomials

Polynomial facts behind the spectrum of the transposition operator, for the polynomials of
`EuclideanWordHurwitz` in `N` variables with rational coefficients.

* `Spectrum.coeff_euler`: the operator `euler N` multiplies the coefficient of `x^α` by `∑ᵢ αᵢ²`.
* `Spectrum.rename_cycleSum`: the polynomial `cycleSum N σ` is symmetric (renaming the variables
  by a permutation does not change it), and it is homogeneous of degree `n`
  (`cycleSum_isHomogeneous`).
* `Spectrum.rename_vandermonde`: renaming the variables by a permutation `π` multiplies the
  Vandermonde product by the sign of `π`. The product is homogeneous of degree
  `0 + 1 + ⋯ + (N - 1)` (`vandermonde_isHomogeneous`) and is not zero (`vandermonde_ne_zero`).
* `Spectrum.eq_zero_of_coeff_strictAnti`: a symmetric polynomial `S`, homogeneous of degree `D`,
  vanishes as soon as the coefficients of `vandermonde N * S` at the strictly decreasing
  exponent vectors of total degree `0 + 1 + ⋯ + (N - 1) + D` vanish.

The last statement holds because `F = vandermonde N * S` changes by the sign of `π` when the
variables are renamed by `π`. So the coefficient of `F` at an exponent vector with two equal
entries is zero, and the coefficient at any other exponent vector is, up to sign, the coefficient
at the strictly decreasing rearrangement.

Nothing here refers to Young diagrams or to class functions.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

namespace Spectrum

/-! ## The operator `euler` on coefficients -/

/-- `euler N` multiplies the monomial `x^β` by `∑ᵢ βᵢ²`. -/
theorem euler_monomial (N : ℕ) (β : Fin N →₀ ℕ) :
    euler N (MvPolynomial.monomial β 1) =
      (∑ i, ((β i : ℕ) : ℚ) ^ 2) • MvPolynomial.monomial β (1 : ℚ) := by
  have h := (MvPolynomial.basisMonomials (Fin N) ℚ).constr_basis ℚ
    (fun α => (∑ i, ((α i : ℕ) : ℚ) ^ 2) • MvPolynomial.monomial α (1 : ℚ)) β
  rw [MvPolynomial.coe_basisMonomials] at h
  exact h

/-- `euler N` multiplies the coefficient of `x^α` by `∑ᵢ αᵢ²`. -/
theorem coeff_euler (N : ℕ) (α : Fin N →₀ ℕ) (F : Poly N) :
    MvPolynomial.coeff α (euler N F) =
      (∑ i, ((α i : ℕ) : ℚ) ^ 2) * MvPolynomial.coeff α F := by
  induction F using MvPolynomial.induction_on' with
  | monomial β c =>
    have hm : MvPolynomial.monomial β c = c • MvPolynomial.monomial β (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, euler_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    simp only [smul_eq_mul]
    by_cases h : β = α
    · rw [if_pos h, h]
      ring
    · rw [if_neg h]
      ring
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-! ## Renaming the variables -/

/-- `cycleSum N σ` is a symmetric polynomial: renaming the variables by a permutation of the
colours does not change it. -/
theorem rename_cycleSum {N n : ℕ} (π : Perm (Fin N)) (σ : Perm (Fin n)) :
    MvPolynomial.rename π (cycleSum N σ) = cycleSum N σ := by
  rw [cycleSum, map_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => π) _ _ fun f => ?_
  show MvPolynomial.rename π
      (if ∀ k, f (σ k) = f k then ∏ k, (MvPolynomial.X (f k) : Poly N) else 0) =
    if ∀ k, π (f (σ k)) = π (f k) then ∏ k, (MvPolynomial.X (π (f k)) : Poly N) else 0
  have hiff : (∀ k, π (f (σ k)) = π (f k)) ↔ ∀ k, f (σ k) = f k :=
    forall_congr' fun k => π.injective.eq_iff
  by_cases h : ∀ k, f (σ k) = f k
  · rw [if_pos h, if_pos (hiff.mpr h), map_prod]
    exact Finset.prod_congr rfl fun k _ => MvPolynomial.rename_X _ _
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), map_zero]

/-- Renaming the variables by a permutation multiplies the Vandermonde product by the sign of
the permutation. -/
theorem rename_vandermonde {N : ℕ} (π : Perm (Fin N)) :
    MvPolynomial.rename π (vandermonde N) =
      ((Equiv.Perm.sign π : ℤ) : ℚ) • vandermonde N := by
  have h := π.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j => (MvPolynomial.X i - MvPolynomial.X j : Poly N))
    (fun i j => (neg_sub (MvPolynomial.X j) (MvPolynomial.X i)).symm)
  rw [MvPolynomial.smul_eq_C_mul, map_intCast, vandermonde, map_prod]
  refine Eq.trans ?_ h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]

/-! ## Degrees -/

/-- The Vandermonde product in `N` variables is homogeneous of degree `0 + 1 + ⋯ + (N - 1)`,
written as the sum over `i` of the number of `j > i`. -/
theorem vandermonde_isHomogeneous (N : ℕ) :
    (vandermonde N).IsHomogeneous (∑ i : Fin N, (N - 1 - (i : ℕ))) := by
  have h : ∀ i : Fin N,
      (∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j : Poly N)).IsHomogeneous
        (N - 1 - (i : ℕ)) := by
    intro i
    have h1 := MvPolynomial.IsHomogeneous.prod (Ioi i)
      (fun j => (MvPolynomial.X i - MvPolynomial.X j : Poly N)) (fun _ => 1)
      (fun j _ => (MvPolynomial.isHomogeneous_X ℚ i).sub (MvPolynomial.isHomogeneous_X ℚ j))
    rwa [Finset.sum_const, Fin.card_Ioi, smul_eq_mul, mul_one] at h1
  unfold vandermonde
  exact MvPolynomial.IsHomogeneous.prod univ _ _ fun i _ => h i

/-- `cycleSum N σ` is homogeneous of degree `n`, the number of sheets. -/
theorem cycleSum_isHomogeneous (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    (cycleSum N σ).IsHomogeneous n := by
  unfold cycleSum
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ => ?_
  by_cases h : ∀ k, f (σ k) = f k
  · rw [if_pos h]
    have h1 := MvPolynomial.IsHomogeneous.prod univ
      (fun k : Fin n => (MvPolynomial.X (f k) : Poly N)) (fun _ => 1)
      (fun k _ => MvPolynomial.isHomogeneous_X ℚ (f k))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  · rw [if_neg h]
    exact MvPolynomial.isHomogeneous_zero (Fin N) ℚ n

/-- The Vandermonde product is not the zero polynomial. -/
theorem vandermonde_ne_zero (N : ℕ) : vandermonde N ≠ 0 := by
  unfold vandermonde
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj h => ?_
  have h2 : i = j := MvPolynomial.X_injective (sub_eq_zero.mp h)
  exact (ne_of_lt (Finset.mem_Ioi.mp hj)) h2

/-! ## Alternating polynomials -/

/-- A polynomial is alternating if renaming the variables by a permutation multiplies it by the
sign of the permutation. -/
def Alternating {N : ℕ} (F : Poly N) : Prop :=
  ∀ π : Perm (Fin N), MvPolynomial.rename π F = ((Equiv.Perm.sign π : ℤ) : ℚ) • F

/-- The Vandermonde product times a symmetric polynomial is alternating. -/
theorem alternating_vandermonde_mul {N : ℕ} {S : Poly N}
    (hS : ∀ π : Perm (Fin N), MvPolynomial.rename π S = S) :
    Alternating (vandermonde N * S) := by
  intro π
  rw [map_mul, rename_vandermonde, hS π, smul_mul_assoc]

/-- If renaming the variables by `π` multiplies `F` by `c`, then `c` times the coefficient of
`F` at the permuted exponent vector is the coefficient at the original one. -/
theorem coeff_mapDomain_of_rename {N : ℕ} {F : Poly N} {π : Perm (Fin N)} {c : ℚ}
    (h : MvPolynomial.rename π F = c • F) (d : Fin N →₀ ℕ) :
    c * MvPolynomial.coeff (d.mapDomain π) F = MvPolynomial.coeff d F := by
  have h1 := MvPolynomial.coeff_rename_mapDomain (π : Fin N → Fin N) π.injective F d
  rw [h, MvPolynomial.coeff_smul, smul_eq_mul] at h1
  exact h1

/-- An alternating polynomial has no monomial with two equal exponents. -/
theorem coeff_eq_zero_of_not_injective {N : ℕ} {F : Poly N} (hF : Alternating F)
    {d : Fin N →₀ ℕ} (hd : ¬Function.Injective d) : MvPolynomial.coeff d F = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hd
  have hfix : d.mapDomain (Equiv.swap i j) = d := by
    ext a
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    by_cases hai : a = i
    · rw [hai, Equiv.swap_apply_left, hij]
    · by_cases haj : a = j
      · rw [haj, Equiv.swap_apply_right, hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
  have hsign : (((Equiv.Perm.sign (Equiv.swap i j) : ℤˣ) : ℤ) : ℚ) = -1 := by
    rw [Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have h1 := coeff_mapDomain_of_rename (hF (Equiv.swap i j)) d
  rw [hfix, hsign] at h1
  linarith

/-- The coefficient of an alternating polynomial at an exponent vector with distinct entries
vanishes if its coefficients at the strictly decreasing exponent vectors with the same sum of
entries vanish: sort the entries. -/
theorem coeff_eq_zero_of_injective {N E : ℕ} {F : Poly N} (hF : Alternating F)
    (hcoeff : ∀ α : Fin N →₀ ℕ, StrictAnti α → ∑ i, α i = E → MvPolynomial.coeff α F = 0)
    {d : Fin N →₀ ℕ} (hd : ∑ i, d i = E) (hinj : Function.Injective d) :
    MvPolynomial.coeff d F = 0 := by
  have hmono : StrictMono ((d : Fin N → ℕ) ∘ Tuple.sort (d : Fin N → ℕ)) :=
    (Tuple.monotone_sort (d : Fin N → ℕ)).strictMono_of_injective
      (hinj.comp (Tuple.sort (d : Fin N → ℕ)).injective)
  have hanti : StrictAnti (((d : Fin N → ℕ) ∘ Tuple.sort (d : Fin N → ℕ)) ∘ Fin.rev) :=
    hmono.comp_strictAnti Fin.rev_strictAnti
  obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin N), ∀ i, π i = Tuple.sort (d : Fin N → ℕ) (Fin.rev i) :=
    ⟨Fin.revPerm.trans (Tuple.sort (d : Fin N → ℕ)), fun _ => rfl⟩
  have hβ : ∀ i, d.mapDomain π.symm i = d (π i) := fun i =>
    Finsupp.mapDomain_equiv_apply (f := π.symm) d i
  have h0 : MvPolynomial.coeff (d.mapDomain π.symm) F = 0 := by
    refine hcoeff _ ?_ ?_
    · intro i j hij
      rw [hβ i, hβ j, hπ i, hπ j]
      exact hanti hij
    · rw [← hd]
      exact Fintype.sum_equiv π _ _ hβ
  have h1 := coeff_mapDomain_of_rename (hF π.symm) d
  rw [h0, mul_zero] at h1
  exact h1.symm

/-- A symmetric polynomial `S`, homogeneous of degree `D`, is zero if the coefficients of
`vandermonde N * S` vanish at every strictly decreasing exponent vector whose entries add up to
`0 + 1 + ⋯ + (N - 1) + D`. -/
theorem eq_zero_of_coeff_strictAnti {N D : ℕ} {S : Poly N}
    (hsym : ∀ π : Perm (Fin N), MvPolynomial.rename π S = S) (hhom : S.IsHomogeneous D)
    (hcoeff : ∀ α : Fin N →₀ ℕ, StrictAnti α →
      ∑ i, α i = (∑ i : Fin N, (N - 1 - (i : ℕ))) + D →
      MvPolynomial.coeff α (vandermonde N * S) = 0) : S = 0 := by
  have halt := alternating_vandermonde_mul hsym
  have hF : (vandermonde N * S).IsHomogeneous ((∑ i : Fin N, (N - 1 - (i : ℕ))) + D) :=
    (vandermonde_isHomogeneous N).mul hhom
  have hzero : vandermonde N * S = 0 := by
    refine MvPolynomial.eq_zero_iff.mpr fun d => ?_
    by_cases hd : ∑ i, d i = (∑ i : Fin N, (N - 1 - (i : ℕ))) + D
    · by_cases hinj : Function.Injective d
      · exact coeff_eq_zero_of_injective halt hcoeff hd hinj
      · exact coeff_eq_zero_of_not_injective halt hinj
    · exact hF.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum])
  exact (mul_eq_zero.mp hzero).resolve_left (vandermonde_ne_zero N)

end Spectrum

end
end Theory.EuclideanWord.Hurwitz
