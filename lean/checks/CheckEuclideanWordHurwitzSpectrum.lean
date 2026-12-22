import math.EuclideanWordHurwitzSpectrum

/-!
# Checks for the spectrum of the transposition operator on class functions

The examples restate the finite set of Young diagrams with `n` boxes, the case of no sheets, the
exponent vector of a diagram and the content read off from it, the vanishing criterion for
alternating polynomials, the dimension bound for the class functions, the diagonal action of the
sum over transpositions on the diagram coefficients, and the trace formula. The trace formula and
the statements built on it keep the two hypotheses `CutJoin n n` and `Independent n`, which are
proved in other files. The axiom reports cover the main results.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Hurwitz
open Equiv

/-- `diagrams n` is the set of the Young diagrams with `n` boxes. -/
example {n : ℕ} {δ : Strings.Diagram} : δ ∈ diagrams n ↔ Strings.size δ = n :=
  mem_diagrams

/-- With no sheets there is exactly one diagram, the empty one. -/
example : diagrams 0 = {0} :=
  Spectrum.diagrams_zero

/-- The exponent vector of a diagram: row length plus `n - 1 - i`. It is strictly decreasing. -/
example (n : ℕ) (δ : Strings.Diagram) (i : Fin n) :
    Spectrum.exponent n δ i = Strings.row n δ i + (n - 1 - (i : ℕ)) :=
  Spectrum.exponent_apply n δ i

example (n : ℕ) (δ : Strings.Diagram) : StrictAnti (Spectrum.exponent n δ) :=
  Spectrum.exponent_strictAnti n δ

/-- Every strictly decreasing exponent vector of the right degree comes from a diagram. -/
example {n : ℕ} {α : Fin n →₀ ℕ} (hα : StrictAnti α)
    (hd : ∑ i, α i = (∑ i : Fin n, (n - 1 - (i : ℕ))) + n) :
    ∃ δ ∈ diagrams n, Spectrum.exponent n δ = α :=
  Spectrum.exists_exponent hα hd

/-- The content is the eigenvalue of `(euler - shift)/2` on the monomial of the diagram. -/
example {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    (Strings.content δ : ℚ) =
      (1 / 2 : ℚ) * (∑ i : Fin n, ((Spectrum.exponent n δ i : ℕ) : ℚ) ^ 2 - shift n n) :=
  Spectrum.content_eq_exponent h

/-- `euler` multiplies the coefficient of `x^α` by `∑ᵢ αᵢ²`. -/
example (N : ℕ) (α : Fin N →₀ ℕ) (F : Poly N) :
    MvPolynomial.coeff α (euler N F) = (∑ i, ((α i : ℕ) : ℚ) ^ 2) * MvPolynomial.coeff α F :=
  Spectrum.coeff_euler N α F

/-- The vanishing criterion for the Vandermonde product times a symmetric polynomial. -/
example {N D : ℕ} {S : Poly N}
    (hsym : ∀ π : Perm (Fin N), MvPolynomial.rename π S = S) (hhom : S.IsHomogeneous D)
    (hcoeff : ∀ α : Fin N →₀ ℕ, StrictAnti α →
      ∑ i, α i = (∑ i : Fin N, (N - 1 - (i : ℕ))) + D →
      MvPolynomial.coeff α (vandermonde N * S) = 0) : S = 0 :=
  Spectrum.eq_zero_of_coeff_strictAnti hsym hhom hcoeff

/-- There are at least as many independent class functions as diagrams, with no hypothesis. -/
example (n : ℕ) : (diagrams n).card ≤ Module.finrank ℚ (classSpace n) :=
  Spectrum.card_diagrams_le_finrank n

/-- The sum over transpositions multiplies the coefficient at the diagram `δ` by its content. -/
example {n : ℕ} (hcj : CutJoin n n) (φ : classSpace n) (δ : ↥(diagrams n)) :
    Spectrum.diagramCoeff n (swapOpClass n φ) δ =
      (Strings.content δ.1 : ℚ) * Spectrum.diagramCoeff n φ δ :=
  Spectrum.diagramCoeff_swapOpClass hcj φ δ

/-- The diagram coefficients determine a class function. -/
example {n : ℕ} (hind : Independent n) : Function.Injective (Spectrum.diagramCoeff n) :=
  Spectrum.diagramCoeff_injective hind

/-- **The trace formula**, under the two hypotheses proved in other files. -/
example (n k : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  trace_swapOpClass_pow n k hcj hind

/-- No sheets: the sum over the diagrams has the single term of the empty diagram. -/
example (k : ℕ) (hcj : CutJoin 0 0) (hind : Independent 0) :
    LinearMap.trace ℚ (classSpace 0) (swapOpClass 0 ^ k) =
      (Strings.content (0 : Strings.Diagram) : ℚ) ^ k := by
  rw [trace_swapOpClass_pow 0 k hcj hind, Spectrum.diagrams_zero, Finset.sum_singleton]

/-- The same statement under the name that does not depend on this top file. -/
example (n k : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  Spectrum.trace_swapOpClass_pow n k hcj hind

/-- The case `k = 1`: the trace of the sum over transpositions is the sum of the contents. -/
example (n : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) :=
  Spectrum.trace_swapOpClass n hcj hind

/-- The dimension of the class functions is the number of diagrams, given `Independent n`. -/
example {n : ℕ} (hind : Independent n) :
    Module.finrank ℚ (classSpace n) = (diagrams n).card :=
  Spectrum.finrank_classSpace_eq_card hind

/-- The coefficient map as a linear equivalence, and the operator in its coordinates. -/
example {n : ℕ} (hcj : CutJoin n n) (hind : Independent n) (k : ℕ) :
    (Spectrum.diagramEquiv hind).conj (swapOpClass n ^ k) =
      Matrix.toLin' (Matrix.diagonal fun δ : ↥(diagrams n) => (Strings.content δ.1 : ℚ) ^ k) :=
  Spectrum.diagramEquiv_conj_pow hcj hind k

#print axioms mem_diagrams
#print axioms Spectrum.diagrams_zero
#print axioms trace_swapOpClass_pow
#print axioms Spectrum.trace_swapOpClass_pow
#print axioms Spectrum.trace_swapOpClass
#print axioms Spectrum.finrank_classSpace_eq_card
#print axioms Spectrum.diagramEquiv_conj_pow
#print axioms Spectrum.diagramCoeff_swapOpClass
#print axioms Spectrum.diagramCoeff_injective
#print axioms Spectrum.card_diagrams_le_finrank
#print axioms Spectrum.eq_zero_of_coeff_strictAnti
#print axioms Spectrum.exists_exponent
#print axioms Spectrum.content_eq_exponent
#print axioms Spectrum.coeff_euler
