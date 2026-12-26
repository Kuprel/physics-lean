import math.EuclideanWordHurwitzClass
import math.EuclideanWordHurwitzOrbits

/-!
# The products of power sums are linearly independent

For a permutation `σ` of `n` sheets, `cycleSum N σ` is the sum of the monomials of the colourings
of the sheets with `N` colours that are constant on the cycles of `σ`. On paper it is the product
of the power sums `p_ℓ` in `N` variables over the cycle lengths `ℓ` of `σ`, fixed points
included. That identity is not proved in this file: the statements are about `cycleSum` as
defined.

This file proves `independent n : Independent n` for every `n`: if `φ` is a rational function of
a permutation of `n` sheets that is constant on conjugacy classes and
`∑_σ φ(σ) cycleSum n σ = 0`, then `φ = 0`. In other words the products of power sums `p_μ`, for
the partitions `μ` of `n`, are linearly independent in `n` variables. This is a classical fact
about symmetric functions. The same holds with any number `N ≥ n` of variables
(`independent_of_le`).

The proof uses no character theory. For a permutation `ρ` colour every sheet by its orbit under
`ρ` (this needs at least as many colours as sheets) and let `m` be the vector of the colour
counts. The coefficient of the monomial `x^m` in `cycleSum N σ` is the number of colourings that
are constant on the cycles of `σ` and have colour counts `m` (`coeff_cycleSum_eq_card`). It is
positive for `σ = ρ`. If it is positive for some `σ`, then a conjugate of `σ` has all its orbits
inside orbits of `ρ` (`exists_conj_orbitPairs_subset`), so either `σ` is conjugate to `ρ` or the
orbit relation of that conjugate is strictly smaller than the one of `ρ`. An induction on the
orbit relation finishes the proof: in the coefficient of `x^m` only the conjugates of `ρ`
survive, with a positive total weight.

Not proved here: nothing is said for fewer variables than sheets, where the statement fails in
general (with one variable `cycleSum 1 σ` does not depend on `σ`). The identification of
`cycleSum` with a product of Mathlib's power sums and the expansion of these products in other
bases of symmetric functions are not treated in this file.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-! ## Colour counts and monomials -/

/-- The colour counts of a colouring `f` of the sheets: the exponent vector whose value at a
colour `c` is the number of sheets of colour `c`. -/
def colourCounts {n N : ℕ} (f : Fin n → Fin N) : Fin N →₀ ℕ :=
  ∑ k, Finsupp.single (f k) 1

theorem colourCounts_apply {n N : ℕ} (f : Fin n → Fin N) (c : Fin N) :
    colourCounts f c = (univ.filter fun k => f k = c).card := by
  rw [colourCounts, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ => Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

/-- The product of the variables of a colouring is the monomial of its colour counts. -/
theorem prod_X_eq_monomial_colourCounts {n N : ℕ} (f : Fin n → Fin N) :
    (∏ k, MvPolynomial.X (f k) : Poly N) = MvPolynomial.monomial (colourCounts f) 1 :=
  (MvPolynomial.monomial_sum_one Finset.univ fun k => Finsupp.single (f k) 1).symm

/-! ## The coefficients of `cycleSum` -/

/-- The colourings of the sheets with `N` colours that are constant on the cycles of `σ` and
have colour counts `m`. -/
def fixedColourings {n N : ℕ} (σ : Perm (Fin n)) (m : Fin N →₀ ℕ) : Finset (Fin n → Fin N) :=
  univ.filter fun g => (∀ k, g (σ k) = g k) ∧ colourCounts g = m

theorem mem_fixedColourings {n N : ℕ} {σ : Perm (Fin n)} {m : Fin N →₀ ℕ} {g : Fin n → Fin N} :
    g ∈ fixedColourings σ m ↔ (∀ k, g (σ k) = g k) ∧ colourCounts g = m := by
  rw [fixedColourings, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The coefficient of the monomial `x^m` in `cycleSum N σ` is the number of colourings that are
constant on the cycles of `σ` and have colour counts `m`. -/
theorem coeff_cycleSum_eq_card {n N : ℕ} (σ : Perm (Fin n)) (m : Fin N →₀ ℕ) :
    (cycleSum N σ).coeff m = ((fixedColourings σ m).card : ℚ) := by
  rw [cycleSum, MvPolynomial.coeff_sum, fixedColourings, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h1 : ∀ k, g (σ k) = g k
  · rw [ite_eq_left h1, prod_X_eq_monomial_colourCounts, MvPolynomial.coeff_monomial]
    by_cases h2 : colourCounts g = m
    · rw [ite_eq_left h2.symm, ite_eq_left (And.intro h1 h2)]
    · have h3 : ¬((∀ k, g (σ k) = g k) ∧ colourCounts g = m) := fun h => h2 h.2
      rw [ite_eq_right (Ne.symm h2), ite_eq_right h3]
  · have h3 : ¬((∀ k, g (σ k) = g k) ∧ colourCounts g = m) := fun h => h1 h.1
    rw [ite_eq_right h1, MvPolynomial.coeff_zero, zero_apply, ite_eq_right h3]

/-! ## Colourings with the colour counts of the orbits of `ρ` -/

/-- With at least as many colours as sheets there is a colouring of the sheets by the orbits of
`ρ`: two sheets have the same colour exactly when they lie in the same orbit. -/
theorem exists_orbit_colouring {n N : ℕ} (h : n ≤ N) (ρ : Perm (Fin n)) :
    ∃ f : Fin n → Fin N, ∀ k l, f k = f l ↔ ρ.SameCycle k l :=
  ⟨fun k => Fin.castLE h (orbitLabel ρ k), fun _ _ =>
    Fin.castLE_inj.trans (orbitLabel_eq_iff ρ)⟩

/-- Let the colouring `f` separate the orbits of `ρ`. If a colouring `g` is constant on the
cycles of `σ` and has the same colour counts as `f`, then some conjugate of `σ` has every orbit
inside an orbit of `ρ`. -/
theorem exists_conj_orbitPairs_subset {n N : ℕ} {σ ρ : Perm (Fin n)} {f g : Fin n → Fin N}
    (hf : ∀ k l, f k = f l → ρ.SameCycle k l) (hg : ∀ k, g (σ k) = g k)
    (hw : colourCounts g = colourCounts f) :
    ∃ π : Perm (Fin n), orbitPairs (π * σ * π⁻¹) ⊆ orbitPairs ρ := by
  obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin n), ∀ k, g k = f (π k) :=
    exists_perm_comp_eq (f := f) (g := g) fun c => by
      rw [← colourCounts_apply, ← colourCounts_apply, hw]
  refine ⟨π, ?_⟩
  have hinv : ∀ k, f ((π * σ * π⁻¹) k) = f k := by
    intro k
    have h1 : (π * σ * π⁻¹) k = π (σ (π.symm k)) := rfl
    have h2 : π (π.symm k) = k := π.apply_symm_apply k
    rw [h1, ← hπ, hg, hπ, h2]
  rintro ⟨k, l⟩ hp
  rw [mem_orbitPairs] at hp ⊢
  exact hf k l (apply_eq_of_sameCycle (f := f) (σ := π * σ * π⁻¹) hinv hp)

/-- Let `φ` be constant on conjugacy classes and vanish on every permutation whose orbit relation
is strictly smaller than the one of `ρ`, and let the colouring `f` separate the orbits of `ρ`. If
some colouring that is constant on the cycles of `σ` has the colour counts of `f`, then
`φ σ = φ ρ` or `φ σ = 0`. -/
theorem eq_or_eq_zero_of_mem_fixedColourings {n N : ℕ} {φ : Perm (Fin n) → ℚ}
    (hφ : φ ∈ classSpace n) {ρ : Perm (Fin n)}
    (hlt : ∀ τ : Perm (Fin n), orbitPairs τ ⊂ orbitPairs ρ → φ τ = 0)
    {f : Fin n → Fin N} (hf : ∀ k l, f k = f l → ρ.SameCycle k l)
    {σ : Perm (Fin n)} {g : Fin n → Fin N}
    (hg : g ∈ fixedColourings σ (colourCounts f)) : φ σ = φ ρ ∨ φ σ = 0 := by
  obtain ⟨hg1, hg2⟩ := mem_fixedColourings.mp hg
  obtain ⟨π, hπ⟩ := exists_conj_orbitPairs_subset hf hg1 hg2
  have h1 : φ (π * σ * π⁻¹) = φ σ := mem_classSpace.mp hφ σ π
  by_cases heq : orbitPairs (π * σ * π⁻¹) = orbitPairs ρ
  · left
    obtain ⟨c, hc⟩ :=
      isConj_iff.mp (isConj_of_sameCycle_iff (sameCycle_iff_of_orbitPairs_eq heq))
    calc φ σ = φ (π * σ * π⁻¹) := h1.symm
      _ = φ (c * (π * σ * π⁻¹) * c⁻¹) := (mem_classSpace.mp hφ (π * σ * π⁻¹) c).symm
      _ = φ ρ := by rw [hc]
  · right
    rw [← h1]
    exact hlt (π * σ * π⁻¹) (Finset.ssubset_iff_subset_ne.mpr ⟨hπ, heq⟩)

/-! ## The induction -/

/-- A weighted sum with natural weights `c σ` vanishes. If the weight of `ρ` is not zero and
every `σ` of nonzero weight has `φ σ = φ ρ` or `φ σ = 0`, then `φ ρ = 0`. -/
theorem eq_zero_of_sum_mul_card {ι : Type*} [Fintype ι] {φ : ι → ℚ} {c : ι → ℕ} {ρ : ι}
    (hρ : c ρ ≠ 0) (h : ∀ σ, c σ ≠ 0 → φ σ = φ ρ ∨ φ σ = 0)
    (hsum : ∑ σ, φ σ * (c σ : ℚ) = 0) : φ ρ = 0 := by
  have key : ∀ σ, φ σ * φ σ * (c σ : ℚ) = φ ρ * (φ σ * (c σ : ℚ)) := by
    intro σ
    by_cases hσ : c σ = 0
    · rw [hσ, Nat.cast_zero]
      ring
    · rcases h σ hσ with h1 | h1
      · rw [h1]
        ring
      · rw [h1]
        ring
  have hsq : ∑ σ, φ σ * φ σ * (c σ : ℚ) = 0 := by
    calc ∑ σ, φ σ * φ σ * (c σ : ℚ) = ∑ σ, φ ρ * (φ σ * (c σ : ℚ)) :=
          Finset.sum_congr rfl fun σ _ => key σ
      _ = φ ρ * ∑ σ, φ σ * (c σ : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hsum, mul_zero]
  have hnn : ∀ σ ∈ (Finset.univ : Finset ι), 0 ≤ φ σ * φ σ * (c σ : ℚ) := fun σ _ =>
    mul_nonneg (mul_self_nonneg (φ σ)) (Nat.cast_nonneg (c σ))
  have h2 : φ ρ * φ ρ * (c ρ : ℚ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsq ρ (Finset.mem_univ ρ)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact mul_self_eq_zero.mp h3
  · exact absurd (Nat.cast_eq_zero.mp h3) hρ

/-- The step of the induction. Let the colouring `f` with `N` colours colour the sheets by the
orbits of `ρ`. A class function `φ` with `∑_σ φ(σ) cycleSum N σ = 0` that vanishes on every
permutation whose orbit relation is strictly smaller than the one of `ρ` vanishes at `ρ`. -/
theorem eq_zero_of_forall_ssubset {n N : ℕ} {φ : Perm (Fin n) → ℚ} (hφ : φ ∈ classSpace n)
    (h0 : (∑ σ : Perm (Fin n), φ σ • cycleSum N σ) = 0) {ρ : Perm (Fin n)}
    {f : Fin n → Fin N} (hf : ∀ k l, f k = f l ↔ ρ.SameCycle k l)
    (hlt : ∀ τ : Perm (Fin n), orbitPairs τ ⊂ orbitPairs ρ → φ τ = 0) : φ ρ = 0 := by
  have hmem : f ∈ fixedColourings ρ (colourCounts f) :=
    mem_fixedColourings.mpr ⟨fun k => (hf (ρ k) k).mpr
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl ρ k)), rfl⟩
  have hsum : ∑ σ : Perm (Fin n),
      φ σ * ((fixedColourings σ (colourCounts f)).card : ℚ) = 0 := by
    have h1 := congrArg (fun q : MvPolynomial _ _ => q.coeff (colourCounts f)) h0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, zero_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h1
    rw [MvPolynomial.coeff_smul, coeff_cycleSum_eq_card, smul_eq_mul]
  refine eq_zero_of_sum_mul_card (φ := φ) (ρ := ρ)
    (c := fun σ => (fixedColourings σ (colourCounts f)).card)
    (Finset.card_ne_zero.mpr ⟨_, hmem⟩) (fun σ hσ => ?_) hsum
  obtain ⟨g, hg⟩ := Finset.card_ne_zero.mp hσ
  exact eq_or_eq_zero_of_mem_fixedColourings hφ hlt (fun k l => (hf k l).mp) hg

/-- **The products of power sums are linearly independent in `N ≥ n` variables.** If `φ` is
constant on conjugacy classes of the permutations of `n` sheets and
`∑_σ φ(σ) cycleSum N σ = 0` as a polynomial in `N ≥ n` variables, then `φ = 0`. -/
theorem independent_of_le {n N : ℕ} (h : n ≤ N) {φ : Perm (Fin n) → ℚ} (hφ : φ ∈ classSpace n)
    (h0 : (∑ σ : Perm (Fin n), φ σ • cycleSum N σ) = 0) : φ = 0 := by
  have key : ∀ (s : Finset (Fin n × Fin n)) (ρ : Perm (Fin n)), orbitPairs ρ = s → φ ρ = 0 := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro ρ hs
      subst hs
      obtain ⟨f, hf⟩ := exists_orbit_colouring h ρ
      exact eq_zero_of_forall_ssubset hφ h0 hf fun τ hτ => ih (orbitPairs τ) hτ τ rfl
  funext ρ
  rw [Pi.zero_apply]
  exact key (orbitPairs ρ) ρ rfl

/-- **The products of power sums are linearly independent.** If `φ` is constant on conjugacy
classes of the permutations of `n` sheets and `∑_σ φ(σ) cycleSum n σ = 0` as a polynomial in `n`
variables, then `φ = 0`. -/
theorem independent (n : ℕ) : Independent n :=
  fun _ hφ h0 => independent_of_le le_rfl hφ h0

/-- Two class functions with the same combination of the polynomials `cycleSum N σ`, `N ≥ n`, are
equal: the map `φ ↦ ∑_σ φ(σ) cycleSum N σ` is injective on the functions that are constant on
conjugacy classes. -/
theorem eq_of_sum_smul_cycleSum_eq {n N : ℕ} (h : n ≤ N) {φ ψ : Perm (Fin n) → ℚ}
    (hφ : φ ∈ classSpace n) (hψ : ψ ∈ classSpace n)
    (he : (∑ σ : Perm (Fin n), φ σ • cycleSum N σ) = ∑ σ : Perm (Fin n), ψ σ • cycleSum N σ) :
    φ = ψ := by
  refine sub_eq_zero.mp (independent_of_le h ((classSpace n).sub_mem hφ hψ) ?_)
  have h1 : ∀ σ : Perm (Fin n),
      (φ - ψ) σ • cycleSum N σ = φ σ • cycleSum N σ - ψ σ • cycleSum N σ := fun σ => by
    rw [Pi.sub_apply, sub_smul]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_sub_distrib, he, sub_self]

end
end Theory.EuclideanWord.Hurwitz
