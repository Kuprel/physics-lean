import math.EuclideanWordHurwitzCutJoin

/-!
# Check: the cut-and-join identity

Restates the main theorem of `EuclideanWordHurwitzCutJoin` with its definitions unfolded, and
prints the axioms it and its main ingredients depend on.
-/

open Equiv Finset MvPolynomial
open Theory.EuclideanWord.Hurwitz
open Theory.EuclideanWord.Hurwitz.CutJoinProof

/-- The cut-and-join identity, as stated in `EuclideanWordHurwitz`. -/
example (N n : ℕ) : CutJoin N n :=
  cutJoin N n

/-- The same statement with `CutJoin` unfolded. -/
example (N n : ℕ) (σ : Perm (Fin n)) :
    ∑ τ ∈ swaps n, vandermonde N * cycleSum N (τ * σ) =
      (1 / 2 : ℚ) • (euler N (vandermonde N * cycleSum N σ) -
        shift N n • (vandermonde N * cycleSum N σ)) :=
  cutJoin N n σ

/-- The case the count of covers uses: as many colours as sheets. -/
example (n : ℕ) : CutJoin n n :=
  cutJoin n n

/-- The operator `euler N` on a monomial. -/
example (N : ℕ) (α : Fin N →₀ ℕ) (c : ℚ) :
    euler N (monomial α c) = (∑ i, ((α i : ℕ) : ℚ) ^ 2) • monomial α c :=
  euler_monomial N α c

/-- The Vandermonde product is an eigenvector of `euler N`. -/
example (N : ℕ) :
    euler N (vandermonde N) = (∑ j ∈ range N, (j : ℚ) ^ 2) • vandermonde N :=
  euler_vandermonde N

/-- The sum of the traces `uTr` in terms of the transpositions. -/
example (N n : ℕ) (σ : Perm (Fin n)) :
    ∑ a : Fin N, ∑ b : Fin N, uTr σ a b =
      (n : Poly N) * ((N : Poly N) * cycleSum N σ) +
        2 * ∑ τ ∈ swaps n, cycleSum N (τ * σ) :=
  sum_uTr σ

#print axioms Theory.EuclideanWord.Hurwitz.cutJoin
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.two_mul_sum_swaps
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.sum_uTr
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.uTr_same
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.uTr_sub
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.X_mul_uTr
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.euler_vandermonde
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.euler_mul
#print axioms Theory.EuclideanWord.Hurwitz.CutJoinProof.sum_theta_vandermonde_mul
