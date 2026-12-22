import math.EuclideanWordHurwitzAlternating
import math.EuclideanWordHurwitzSpectrumCount

/-!
# Branched covers of the torus: diagonalising the transposition operator

`swapOpClass n` is the operator "sum over the products with all transpositions" on the functions
of a permutation of `n` sheets that are constant on conjugacy classes. This file diagonalises it,
assuming the two statements `CutJoin n n` and `Independent n` of the shared definition files
(they are hypotheses here and are proved in other files).

Take `n` variables. A class function `φ` is sent to the polynomial
`F(φ) = vandermonde n * ∑_σ φ(σ) cycleSum n σ`, and then to its coefficients at the exponent
vectors of the Young diagrams with `n` boxes: `Spectrum.diagramCoeff n φ δ`.

* `diagramCoeff_swapOpClass`: by `CutJoin n n` the operator `swapOpClass n` acts on `F(φ)` as
  `(euler - shift)/2`, which multiplies the coefficient at the exponent vector of the diagram `δ`
  by the content of `δ`.
* `diagramCoeff_injective`: `F(φ)` is alternating and homogeneous, so it vanishes when its
  coefficients at the exponent vectors of the diagrams vanish; then `∑_σ φ(σ) cycleSum n σ = 0`,
  and `Independent n` gives `φ = 0`.
* `finrank_classSpace`: so the class functions have dimension at most the number of diagrams, and
  `EuclideanWordHurwitzSpectrumCount` gives the reverse inequality.
* `diagramEquiv`: hence the coefficient map is a linear equivalence that carries `swapOpClass n`
  to the diagonal operator with entries the contents, and
  `Spectrum.trace_swapOpClass_pow`: `trace (swapOpClass n ^ k) = ∑_δ c(δ)^k`.

All names of this file are in the namespace `Spectrum`. The trace formula is stated once more, in
the namespace of the shared definitions, in `EuclideanWordHurwitzSpectrum`.

The coefficients `diagramCoeff n φ δ` are, up to normalisation, the pairings of `φ` with the
irreducible characters of the symmetric group, but characters are not defined or used. Not proved
here: `CutJoin` and `Independent` themselves.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

namespace Spectrum

/-! ## The symmetric polynomial of a function on permutations -/

/-- The polynomial `∑_σ φ(σ) cycleSum n σ` in `n` variables, linear in the function `φ`. -/
def symPoly (n : ℕ) : (Perm (Fin n) → ℚ) →ₗ[ℚ] Poly n where
  toFun φ := ∑ σ, φ σ • cycleSum n σ
  map_add' φ ψ := by
    show ∑ σ, (φ σ + ψ σ) • cycleSum n σ = ∑ σ, φ σ • cycleSum n σ + ∑ σ, ψ σ • cycleSum n σ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => add_smul _ _ _
  map_smul' c φ := by
    show ∑ σ, (c * φ σ) • cycleSum n σ = c • ∑ σ, φ σ • cycleSum n σ
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => mul_smul _ _ _

/-- The value of `symPoly`. -/
theorem symPoly_apply (n : ℕ) (φ : Perm (Fin n) → ℚ) :
    symPoly n φ = ∑ σ, φ σ • cycleSum n σ :=
  rfl

/-- `symPoly n φ` is a symmetric polynomial. -/
theorem rename_symPoly (n : ℕ) (φ : Perm (Fin n) → ℚ) (π : Perm (Fin n)) :
    MvPolynomial.rename π (symPoly n φ) = symPoly n φ := by
  rw [symPoly_apply, map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [map_smul, rename_cycleSum]

/-- `symPoly n φ` is homogeneous of degree `n`. -/
theorem symPoly_isHomogeneous (n : ℕ) (φ : Perm (Fin n) → ℚ) :
    (symPoly n φ).IsHomogeneous n := by
  rw [symPoly_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ =>
    (MvPolynomial.homogeneousSubmodule (Fin n) ℚ n).smul_mem _ (cycleSum_isHomogeneous n σ)

/-! ## The sum over transpositions on polynomials -/

/-- Summing a function over the products with all transpositions, on the polynomial side. No
hypothesis is needed: a transposition is its own inverse. -/
theorem vandermonde_mul_symPoly_swapOp (n : ℕ) (φ : Perm (Fin n) → ℚ) :
    vandermonde n * symPoly n (swapOp n φ) =
      ∑ σ, φ σ • ∑ τ ∈ swaps n, vandermonde n * cycleSum n (τ * σ) := by
  have hswap : ∀ τ ∈ swaps n, ∀ σ : Perm (Fin n), τ * (τ * σ) = σ := by
    intro τ hτ σ
    obtain ⟨x, y, -, rfl⟩ := mem_swaps.mp hτ
    exact Equiv.swap_mul_self_mul x y σ
  calc vandermonde n * symPoly n (swapOp n φ)
      = ∑ σ, ∑ τ ∈ swaps n, φ (τ * σ) • (vandermonde n * cycleSum n σ) := by
        rw [symPoly_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [swapOp_apply, mul_smul_comm, Finset.sum_smul]
    _ = ∑ τ ∈ swaps n, ∑ σ, φ (τ * σ) • (vandermonde n * cycleSum n σ) := Finset.sum_comm
    _ = ∑ τ ∈ swaps n, ∑ σ, φ σ • (vandermonde n * cycleSum n (τ * σ)) := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
        show φ (τ * σ) • (vandermonde n * cycleSum n σ) =
          φ (τ * σ) • (vandermonde n * cycleSum n (τ * (τ * σ)))
        rw [hswap τ hτ σ]
    _ = ∑ σ, ∑ τ ∈ swaps n, φ σ • (vandermonde n * cycleSum n (τ * σ)) := Finset.sum_comm
    _ = ∑ σ, φ σ • ∑ τ ∈ swaps n, vandermonde n * cycleSum n (τ * σ) :=
        Finset.sum_congr rfl fun σ _ => Finset.smul_sum.symm

/-- By the cut-and-join identity, summing over the products with all transpositions acts on
`vandermonde n * symPoly n φ` as the operator `(euler - shift)/2`. -/
theorem vandermonde_mul_symPoly_swapOp_eq {n : ℕ} (hcj : CutJoin n n) (φ : Perm (Fin n) → ℚ) :
    vandermonde n * symPoly n (swapOp n φ) =
      (1 / 2 : ℚ) • (euler n (vandermonde n * symPoly n φ) -
        shift n n • (vandermonde n * symPoly n φ)) := by
  have hV : vandermonde n * symPoly n φ = ∑ σ, φ σ • (vandermonde n * cycleSum n σ) := by
    rw [symPoly_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => mul_smul_comm _ _ _
  rw [vandermonde_mul_symPoly_swapOp, hV, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hcj σ, map_smul, smul_comm (shift n n) (φ σ), ← smul_sub]
  exact smul_comm _ _ _

/-! ## The coefficients at the diagrams -/

/-- The coefficient of the monomial with the exponent vector of the diagram `δ` in
`vandermonde n * ∑_σ φ(σ) cycleSum n σ`, as a linear map from the class functions to the
functions on the diagrams with `n` boxes. -/
def diagramCoeff (n : ℕ) : classSpace n →ₗ[ℚ] (↥(diagrams n) → ℚ) :=
  LinearMap.pi fun δ =>
    MvPolynomial.lcoeff ℚ (exponent n δ.1) ∘ₗ LinearMap.mulLeft ℚ (vandermonde n) ∘ₗ
      symPoly n ∘ₗ (classSpace n).subtype

/-- The value of `diagramCoeff` at a diagram. -/
theorem diagramCoeff_apply (n : ℕ) (φ : classSpace n) (δ : ↥(diagrams n)) :
    diagramCoeff n φ δ =
      MvPolynomial.coeff (exponent n δ.1) (vandermonde n * symPoly n (φ : Perm (Fin n) → ℚ)) :=
  rfl

/-- **The sum over transpositions is diagonal on the diagram coefficients**, with the content of
the diagram as eigenvalue. -/
theorem diagramCoeff_swapOpClass {n : ℕ} (hcj : CutJoin n n) (φ : classSpace n)
    (δ : ↥(diagrams n)) :
    diagramCoeff n (swapOpClass n φ) δ = (Strings.content δ.1 : ℚ) * diagramCoeff n φ δ := by
  have h : ((swapOpClass n φ : classSpace n) : Perm (Fin n) → ℚ) =
      swapOp n (φ : Perm (Fin n) → ℚ) := rfl
  rw [diagramCoeff_apply, diagramCoeff_apply, h, vandermonde_mul_symPoly_swapOp_eq hcj,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_sub, coeff_euler, MvPolynomial.coeff_smul,
    content_eq_exponent (mem_diagrams.mp δ.2)]
  simp only [smul_eq_mul]
  ring

/-- The same for the powers of the operator. -/
theorem diagramCoeff_pow {n : ℕ} (hcj : CutJoin n n) (k : ℕ) (φ : classSpace n)
    (δ : ↥(diagrams n)) :
    diagramCoeff n ((swapOpClass n ^ k) φ) δ =
      (Strings.content δ.1 : ℚ) ^ k * diagramCoeff n φ δ := by
  induction k generalizing φ with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_mul]
  | succ k ih =>
    rw [pow_succ' (swapOpClass n) k, Module.End.mul_apply, diagramCoeff_swapOpClass hcj, ih,
      pow_succ' (Strings.content δ.1 : ℚ) k, mul_assoc]

/-- **The diagram coefficients determine a class function.** -/
theorem diagramCoeff_injective {n : ℕ} (hind : Independent n) :
    Function.Injective (diagramCoeff n) := by
  refine (injective_iff_map_eq_zero (diagramCoeff n)).mpr fun φ hφ => ?_
  have hS : symPoly n (φ : Perm (Fin n) → ℚ) = 0 := by
    refine eq_zero_of_coeff_strictAnti (rename_symPoly n φ) (symPoly_isHomogeneous n φ)
      fun α hα hd => ?_
    obtain ⟨δ, hδ, rfl⟩ := exists_exponent hα hd
    exact (diagramCoeff_apply n φ ⟨δ, hδ⟩).symm.trans (congrFun hφ ⟨δ, hδ⟩)
  exact Subtype.ext (hind φ.1 φ.2 ((symPoly_apply n φ.1).symm.trans hS))

/-! ## The dimension, the equivalence and the trace -/

/-- The class functions on the permutations of `n` sheets have the dimension of the functions on
the Young diagrams with `n` boxes. -/
theorem finrank_classSpace {n : ℕ} (hind : Independent n) :
    Module.finrank ℚ (classSpace n) = Module.finrank ℚ (↥(diagrams n) → ℚ) := by
  refine le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (diagramCoeff_injective hind)) ?_
  rw [Module.finrank_pi, Fintype.card_coe]
  exact card_diagrams_le_finrank n

/-- Given the linear independence `Independent n`, the space of class functions on the
permutations of `n` sheets has dimension the number of Young diagrams with `n` boxes. -/
theorem finrank_classSpace_eq_card {n : ℕ} (hind : Independent n) :
    Module.finrank ℚ (classSpace n) = (diagrams n).card := by
  rw [finrank_classSpace hind, Module.finrank_pi, Fintype.card_coe]

/-- The diagram coefficients as a linear equivalence between the class functions and the
functions on the diagrams with `n` boxes. -/
def diagramEquiv {n : ℕ} (hind : Independent n) : classSpace n ≃ₗ[ℚ] (↥(diagrams n) → ℚ) :=
  (diagramCoeff n).linearEquivOfInjective (diagramCoeff_injective hind) (finrank_classSpace hind)

/-- `diagramEquiv` is the map `diagramCoeff`. -/
theorem diagramEquiv_apply {n : ℕ} (hind : Independent n) (φ : classSpace n) :
    diagramEquiv hind φ = diagramCoeff n φ :=
  rfl

/-- In the coordinates of `diagramEquiv`, the `k`-th power of the sum over transpositions is the
diagonal matrix with entries `c(δ)^k`. -/
theorem diagramEquiv_conj_pow {n : ℕ} (hcj : CutJoin n n) (hind : Independent n) (k : ℕ) :
    (diagramEquiv hind).conj (swapOpClass n ^ k) =
      Matrix.toLin' (Matrix.diagonal fun δ : ↥(diagrams n) => (Strings.content δ.1 : ℚ) ^ k) := by
  refine LinearMap.ext fun g => funext fun δ => ?_
  rw [LinearEquiv.conj_apply_apply, diagramEquiv_apply, diagramCoeff_pow hcj,
    ← diagramEquiv_apply hind, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply,
    Matrix.mulVec_diagonal]

/-- **The trace of the powers of the sum over transpositions** on the class functions is the
power sum of the contents of the Young diagrams with `n` boxes, given the cut-and-join identity
and the linear independence of the polynomials `cycleSum n σ`. -/
theorem trace_swapOpClass_pow (n k : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k := by
  rw [← LinearMap.trace_conj' (swapOpClass n ^ k) (diagramEquiv hind),
    diagramEquiv_conj_pow hcj hind k, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
  exact Finset.sum_coe_sort (diagrams n) fun δ => (Strings.content δ : ℚ) ^ k

/-- The case `k = 1`: the trace of the sum over transpositions is the sum of the contents. -/
theorem trace_swapOpClass (n : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) := by
  have h := trace_swapOpClass_pow n 1 hcj hind
  rw [pow_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun δ _ => pow_one _

end Spectrum

end
end Theory.EuclideanWord.Hurwitz
