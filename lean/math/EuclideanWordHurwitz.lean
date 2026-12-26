import Mathlib
import math.Irreducible

/-!
# Branched covers of the torus: shared definitions

A cover of the torus by `n` sheets with `k` simple branch points is described by two permutations
`a`, `b` of the sheets and `k` transpositions `τ₁, …, τₖ` with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`. That
description, the monodromy of a covering map, is not formalized: these files work with the
tuples of permutations only. Counting the tuples comes down to the spectrum of one operator:
multiplication by the sum of all transpositions, acting on the functions of a permutation that
are constant on conjugacy classes.

This file fixes the definitions used to find that spectrum without the character theory of the
symmetric group. A permutation `σ` is sent to a polynomial in `N` variables, the sum of the
monomials of the colourings of the sheets that are constant on the cycles of `σ`. After
multiplication by the Vandermonde product, multiplying `σ` by all transpositions becomes an
operator that is diagonal on monomials. `CutJoin` states that identity. This file proves nothing.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-- Polynomials in `N` variables with rational coefficients. -/
abbrev Poly (N : ℕ) := MvPolynomial (Fin N) ℚ

open scoped Classical in
/-- The transpositions of `n` sheets. -/
def swaps (n : ℕ) : Finset (Perm (Fin n)) := univ.filter fun τ => τ.IsSwap

/-- The sum of the monomials `∏ₖ x_{f k}` over the colourings `f` of the sheets with `N` colours
that are constant on the cycles of `σ`. For cycle lengths `ℓ₁, ℓ₂, …`, fixed points included, it
is the product of power sums `p_{ℓ₁} p_{ℓ₂} ⋯`. -/
def cycleSum (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Poly N :=
  ∑ f : Fin n → Fin N, if ∀ k, f (σ k) = f k then ∏ k, MvPolynomial.X (f k) else 0

/-- The Vandermonde product `∏_{i<j} (xᵢ - xⱼ)`. -/
def vandermonde (N : ℕ) : Poly N :=
  ∏ i : Fin N, ∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j)

/-- The operator `∑ᵢ (xᵢ ∂ᵢ)²`. It multiplies the monomial `x^α` by `∑ᵢ αᵢ²`. -/
def euler (N : ℕ) : Poly N →ₗ[ℚ] Poly N :=
  (MvPolynomial.basisMonomials (Fin N) ℚ).constr ℚ fun α =>
    (∑ i, ((α i : ℕ) : ℚ) ^ 2) • MvPolynomial.monomial α (1 : ℚ)

/-- The constant subtracted from `euler`: `∑_{j<N} j² + (2N - 1) n`. -/
def shift (N n : ℕ) : ℚ := (∑ j ∈ range N, (j : ℚ) ^ 2) + (2 * (N : ℚ) - 1) * n

/-- The cut-and-join identity in `N` variables for permutations of `n` sheets: after
multiplication by the Vandermonde product, summing over all transpositions is the diagonal
operator `(euler - shift)/2`. -/
def CutJoin (N n : ℕ) : Prop :=
  ∀ σ : Perm (Fin n),
    ∑ τ ∈ swaps n, vandermonde N * cycleSum N (τ * σ) =
      (1 / 2 : ℚ) • (euler N (vandermonde N * cycleSum N σ) -
        shift N n • (vandermonde N * cycleSum N σ))

end
end Theory.EuclideanWord.Hurwitz
