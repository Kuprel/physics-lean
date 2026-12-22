import math.EuclideanWordHurwitzSpectrumMap

/-!
# Branched covers of the torus: the spectrum of the transposition operator

`swapOpClass n` is the operator "sum over the products with all transpositions" on the functions
of a permutation of `n` sheets that are constant on conjugacy classes. This file states the
result of this group of files in the namespace of the shared definitions:

  `trace (swapOpClass n ^ k) = ∑ over the Young diagrams δ with n boxes of c(δ)^k`,

where `c(δ)` is the content of the diagram (`trace_swapOpClass_pow`). In words: the operator is
diagonalisable, with one eigenvalue `c(δ)` for each diagram with `n` boxes.

The theorem has two hypotheses, which are statements of the shared definition files and are
proved in other files: the cut-and-join identity `CutJoin n n` and the linear independence
`Independent n` of the polynomials `cycleSum n σ` over the class functions. Under these
hypotheses the proof is complete and uses no character theory: `EuclideanWordHurwitzSpectrumMap`
sends a class function `φ` to the coefficients of `vandermonde n * ∑_σ φ(σ) cycleSum n σ` at the
exponent vectors of the diagrams, shows that this map is a linear equivalence, and shows that it
carries the operator to the diagonal matrix of the contents.

This file contains only that one statement. It is the theorem `Spectrum.trace_swapOpClass_pow`
of `EuclideanWordHurwitzSpectrumMap`, stated once more under the name without `Spectrum`.

Not proved here: `CutJoin` and `Independent`; the count of the covers, which is `n!` times this
trace; any closed form of the sum of `c(δ)^k`.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false

/-- **The spectrum of the sum over transpositions on class functions.** Given the cut-and-join
identity `CutJoin n n` and the linear independence `Independent n`, the trace of the `k`-th power
of `swapOpClass n` is the sum of `c(δ)^k` over the Young diagrams `δ` with `n` boxes, where `c`
is the content. -/
theorem trace_swapOpClass_pow (n k : ℕ) (hcj : CutJoin n n) (hind : Independent n) :
    LinearMap.trace ℚ (classSpace n) (swapOpClass n ^ k) =
      ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k :=
  Spectrum.trace_swapOpClass_pow n k hcj hind

end
end Theory.EuclideanWord.Hurwitz
