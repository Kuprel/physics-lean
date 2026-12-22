import math.EuclideanWordHurwitzCutJoinTrace

/-!
# The cut-and-join identity in polynomial form

Fix `n` sheets and `N` colours. For a permutation `σ` of the sheets, `cycleSum N σ` is the sum of
the monomials `∏ₖ x_{f k}` over the colourings `f` of the sheets that are constant on the cycles
of `σ`. On paper it is the product over the cycles of `σ` of the power sums `∑_a x_a^ℓ` in `N`
variables, `ℓ` the length of the cycle; that identification is not used and not proved here.
Multiplying `σ` by a transposition either cuts one cycle into two or joins two cycles into one.
This file proves the resulting identity, for all `N` and `n` and every `σ`:

`∑_τ V · cycleSum N (τ σ) = ½ (E (V · cycleSum N σ) - shift N n · V · cycleSum N σ)`.

The sum is over all transpositions `τ` of the sheets, `V = ∏_{i<j} (x_i - x_j)` is the
Vandermonde product, `E = ∑_a (x_a ∂/∂x_a)²` is `euler N`, and
`shift N n = ∑_{j<N} j² + (2N - 1) n`. In the words of `EuclideanWordHurwitz` this is
`CutJoin N n`; the theorem is `cutJoin`, and it has no hypotheses.

The mathematics is the cut-and-join equation of Goulden and Jackson (1997), here in the form with
the Vandermonde factor, in which the sum over transpositions becomes the second-order operator
`E` of free fermions on a circle (Douglas 1993 for two-dimensional Yang–Mills theory, Dijkgraaf
1995 for covers of the torus).

## Proof

Matrices are indexed by the colourings (`EuclideanWordHurwitzCutJoinMatrix`). Let `T` be the
permutation matrix of `σ` times the diagonal matrix of the monomials, so that `tr T = P`, where
`P = cycleSum N σ`. Let `Ea a b` recolour one sheet from `b` to `a` and put
`u a b = tr (Ea a b * Ea b a * T)` (`uTr`). `EuclideanWordHurwitzCutJoinTrace` proves

* `∑_{a,b} u a b = n N P + 2 ∑_τ cycleSum N (τ σ)`;
* `u a a = ϑ_a ϑ_a P` with `ϑ_a = x_a ∂/∂x_a`, so `∑_a u a a = E P`;
* `u a b - u b a = ϑ_a P - ϑ_b P` and `x_b · u a b = x_a · u b a`, so
  `(x_a - x_b) (u a b + u b a) = (x_a + x_b) (ϑ_a P - ϑ_b P)`.

For `a < b` the Vandermonde product is `(x_a - x_b) · cof a b`, so multiplying by `V` removes
the denominators. On the other side, `E (V P) = E V · P + V · E P + 2 ∑_c ϑ_c V · ϑ_c P` with
`E V = (∑_{j<N} j²) V` and `∑_c ϑ_c V · ϑ_c P = ∑_{a<b} cof a b · (x_a ϑ_a P - x_b ϑ_b P)`
(`EuclideanWordHurwitzCutJoinPoly`). Comparing the two sides, with `∑_a ϑ_a P = n P`, gives the
identity.

## What is not proved here

This file proves only the identity `CutJoin N n`. It says nothing about the functions of a
permutation that are constant on conjugacy classes, about the eigenvalues of the sum of all
transpositions, or about the number of covers of the torus. It does not identify `cycleSum` with
a product of Mathlib's power sums, and it does not use the characters of the symmetric group.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset MvPolynomial

namespace CutJoinProof

/-- Dividing by two: if `2 x = y` then `x = ½ y`. -/
theorem half_smul_of_two_mul {N : ℕ} {x y : Poly N} (h : 2 * x = y) : x = (1 / 2 : ℚ) • y := by
  rw [← h, two_mul, ← two_smul ℚ x, smul_smul]
  norm_num

/-- For two colours `a < b`: the two mirror traces, multiplied by the Vandermonde product. -/
theorem vandermonde_mul_uTr_add {N n : ℕ} (σ : Perm (Fin n)) {a b : Fin N} (hab : a < b) :
    vandermonde N * (uTr σ a b + uTr σ b a) =
      2 * (cof a b * (X a * theta a (cycleSum N σ) - X b * theta b (cycleSum N σ))) -
        vandermonde N * (theta a (cycleSum N σ) + theta b (cycleSum N σ)) := by
  have hV : (X a - X b) * cof a b = vandermonde N := mul_cof hab
  have hC3 : (X a - X b) * (uTr σ a b + uTr σ b a) =
      (X a + X b) * (theta a (cycleSum N σ) - theta b (cycleSum N σ)) := by
    linear_combination (X a + X b) * uTr_sub σ a b - 2 * X_mul_uTr σ a b
  linear_combination cof a b * hC3 -
    (uTr σ a b + uTr σ b a + theta a (cycleSum N σ) + theta b (cycleSum N σ)) * hV

/-- The off-diagonal traces, multiplied by the Vandermonde product and summed over the pairs of
colours `a < b`. -/
theorem vandermonde_mul_sum_uTr {N n : ℕ} (σ : Perm (Fin n)) :
    vandermonde N * ∑ a : Fin N, ∑ b ∈ Ioi a, (uTr σ a b + uTr σ b a) =
      2 * ∑ a : Fin N, ∑ b ∈ Ioi a,
          cof a b * (X a * theta a (cycleSum N σ) - X b * theta b (cycleSum N σ)) -
        vandermonde N *
          ∑ a : Fin N, ∑ b ∈ Ioi a, (theta a (cycleSum N σ) + theta b (cycleSum N σ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b hb => vandermonde_mul_uTr_add σ (Finset.mem_Ioi.mp hb)

/-- `∑_{a<b} (ϑ_a P + ϑ_b P) = (N - 1) n P`: every colour is in `N - 1` pairs. -/
theorem sum_Ioi_theta_add {N n : ℕ} (σ : Perm (Fin n)) :
    ∑ a : Fin N, ∑ b ∈ Ioi a, (theta a (cycleSum N σ) + theta b (cycleSum N σ)) =
      (N : Poly N) * ((n : Poly N) * cycleSum N σ) - (n : Poly N) * cycleSum N σ := by
  have ht : ∑ a : Fin N, ∑ _b : Fin N, theta a (cycleSum N σ) =
      ∑ a : Fin N, theta a (cycleSum N σ) +
        ∑ a : Fin N, ∑ b ∈ Ioi a, (theta a (cycleSum N σ) + theta b (cycleSum N σ)) :=
    sum_sum_triangle fun (a _b : Fin N) => theta a (cycleSum N σ)
  have hs : ∑ a : Fin N, ∑ _b : Fin N, theta a (cycleSum N σ) =
      (N : Poly N) * ((n : Poly N) * cycleSum N σ) := by
    rw [Finset.sum_comm, sum_theta_cycleSum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn : ∑ a : Fin N, theta a (cycleSum N σ) = (n : Poly N) * cycleSum N σ :=
    sum_theta_cycleSum σ
  linear_combination hs - ht - hn

/-- The constant `shift N n` as a polynomial. -/
theorem C_shift (N n : ℕ) :
    (C (shift N n) : Poly N) =
      C (∑ j ∈ range N, (j : ℚ) ^ 2) + (2 * (N : Poly N) - 1) * (n : Poly N) := by
  rw [shift]
  simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, map_one]

/-- The cut-and-join identity without the factor `½`. -/
theorem two_mul_sum_swaps (N : ℕ) {n : ℕ} (σ : Perm (Fin n)) :
    2 * ∑ τ ∈ swaps n, vandermonde N * cycleSum N (τ * σ) =
      euler N (vandermonde N * cycleSum N σ) -
        shift N n • (vandermonde N * cycleSum N σ) := by
  have h1 : ∑ a : Fin N, ∑ b : Fin N, uTr σ a b =
      (n : Poly N) * ((N : Poly N) * cycleSum N σ) +
        2 * ∑ τ ∈ swaps n, cycleSum N (τ * σ) :=
    sum_uTr σ
  have h2 : ∑ a : Fin N, ∑ b : Fin N, uTr σ a b =
      ∑ a : Fin N, uTr σ a a + ∑ a : Fin N, ∑ b ∈ Ioi a, (uTr σ a b + uTr σ b a) :=
    sum_sum_triangle fun a b : Fin N => uTr σ a b
  have h3 : ∑ a : Fin N, uTr σ a a = euler N (cycleSum N σ) := by
    rw [euler_eq_sum_theta]
    exact Finset.sum_congr rfl fun a _ => uTr_same σ a
  have h4 := vandermonde_mul_sum_uTr (N := N) σ
  have h5 : ∑ c : Fin N, theta c (vandermonde N) * theta c (cycleSum N σ) =
      ∑ a : Fin N, ∑ b ∈ Ioi a,
        cof a b * (X a * theta a (cycleSum N σ) - X b * theta b (cycleSum N σ)) :=
    sum_theta_vandermonde_mul fun c : Fin N => theta c (cycleSum N σ)
  have h6 := sum_Ioi_theta_add (N := N) σ
  have h7 := euler_mul N (vandermonde N) (cycleSum N σ)
  have h8 : euler N (vandermonde N) = C (∑ j ∈ range N, (j : ℚ) ^ 2) * vandermonde N := by
    rw [euler_vandermonde, smul_eq_C_mul]
  have h9 : ∑ τ ∈ swaps n, vandermonde N * cycleSum N (τ * σ) =
      vandermonde N * ∑ τ ∈ swaps n, cycleSum N (τ * σ) :=
    (Finset.mul_sum _ _ _).symm
  rw [smul_eq_C_mul, C_shift]
  linear_combination 2 * h9 - vandermonde N * h1 + vandermonde N * h2 + vandermonde N * h3 + h4 -
    2 * h5 - vandermonde N * h6 - h7 - cycleSum N σ * h8

end CutJoinProof

/-- **The cut-and-join identity.** For every permutation `σ` of the `n` sheets, the sum over all
transpositions `τ` of `V · cycleSum N (τ σ)` is `½ (E (V · cycleSum N σ) - shift N n · V ·
cycleSum N σ)`, where `V` is the Vandermonde product in `N` variables and `E = ∑_a (x_a ∂/∂x_a)²`.
It holds for all `N` and `n`. -/
theorem cutJoin (N n : ℕ) : CutJoin N n := by
  intro σ
  exact CutJoinProof.half_smul_of_two_mul (CutJoinProof.two_mul_sum_swaps N σ)

end
end Theory.EuclideanWord.Hurwitz
