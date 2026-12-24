import math.EuclideanWordHurwitzCountPairs
import math.EuclideanWordHurwitzCutJoin
import math.EuclideanWordHurwitzIndependent
import math.EuclideanWordHurwitzSpectrum

/-!
# Branched covers of the torus: the count

Gross and Taylor (1993) read the `1/N` expansion of two-dimensional Yang–Mills theory as a sum
over maps from string worldsheets to the spacetime surface. For a torus these maps include the
covers of the torus by `n` sheets with `k` simple branch points. Their sum also has a second
orientation and further terms, which come from the `(|λ| - |μ|)²` part of the Casimir and are not
treated in this file. A cover is described by two permutations `a`, `b` of the sheets and `k`
transpositions `τ₁, …, τₖ` with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1`, and `coverCount n k` is the number of
these tuples.

This file proves the classical count (Frobenius, Hurwitz; Dijkgraaf 1995 for the torus), for
every `n` and every `k`, with no hypotheses:

  `coverCount n k = n! · ∑_δ c(δ)^k`      (`coverCount_eq`),

where the sum is over the Young diagrams `δ` with `n` boxes and `c(δ)` is the content of `δ`: the
sum over its boxes of the column index minus the row index. The same contents appear in the `1/N`
expansion of the torus partition function in `EuclideanWordTorusCorrection`.

The textbook proof uses the characters of the symmetric group. The proof here does not. It
combines four results of the files of this group:

* `coverCount_eq_trace` (`EuclideanWordHurwitzCount`): the count is `n!` times the trace of the
  `k`-th power of the operator "sum over the products with all transpositions" on the functions
  of a permutation that are constant on conjugacy classes;
* `cutJoin` (`EuclideanWordHurwitzCutJoin`): the cut-and-join identity, by which that operator
  becomes diagonal on monomials after multiplication by the Vandermonde product;
* `independent` (`EuclideanWordHurwitzIndependent`): the products of power sums are linearly
  independent;
* `trace_swapOpClass_pow` (`EuclideanWordHurwitzSpectrum`, with the proof in
  `EuclideanWordHurwitzSpectrumMap`): given these two, the trace is the sum of `c(δ)^k` over the
  diagrams with `n` boxes.

## Corollaries

* `sum_content_pow`, `sum_content_sq`: `∑_δ c(δ)^k = coverCount n k / n!`. For `k = 2` this is
  the sum of squared contents that enters the `1/N²` coefficient of the torus partition function.
* `factorial_dvd_coverCount`: `n!` divides the count.
* `coverCount_zero`: without branch points the count is `n!` times the number of diagrams with
  `n` boxes. The tuples are then the commuting pairs of permutations
  (`card_commute_eq_factorial_mul_card_diagrams`), and there are as many diagrams with `n` boxes
  as partitions of `n` (`card_diagrams_eq_card_partition`).
* `coverCount_odd`: the count vanishes for odd `k`, because transposing a diagram reverses the
  sign of its content (`sum_content_pow_odd`).
* `coverCount_two`: for two sheets the count is `2 (1 + (-1)^k)`; the two diagrams with two boxes
  have contents `1` and `-1`.
* `coverCount_no_sheets`: for no sheets the count is `0^k`.

The generating function over `n` is in `EuclideanWordBranchedCoversSeries`.

## What is counted, and what is not proved

`coverCount n k` counts tuples of permutations: all covers, connected or not, with labelled
sheets and labelled branch points. Not proved here:

* the identification of these tuples with geometric covering maps of the torus (the monodromy
  correspondence, which needs the theory of covering spaces);
* the count of the connected covers alone;
* the derivation of the Yang–Mills partition function from the gauge theory: Migdal's formula
  remains an input, as in rows 7l and 7n of the roadmap.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

/-! ## The count -/

/-- The count of covers, with rational values: `coverCount n k = n! · ∑_δ c(δ)^k`, the sum over
the Young diagrams `δ` with `n` boxes. -/
theorem coverCount_eq_rat (n k : ℕ) :
    (coverCount n k : ℚ) =
      (n.factorial : ℚ) * ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k := by
  rw [coverCount_eq_trace, trace_swapOpClass_pow n k (cutJoin n n) (independent n)]

/-- **The count of branched covers of the torus.** The number of tuples `(a, b, τ₁, …, τₖ)` of
two permutations of `n` sheets and `k` transpositions with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1` is `n!`
times the sum of `c(δ)^k` over the Young diagrams `δ` with `n` boxes, where `c` is the content.
It holds for every `n` and every `k`. -/
theorem coverCount_eq (n k : ℕ) :
    (coverCount n k : ℤ) = (n.factorial : ℤ) * ∑ δ ∈ diagrams n, Strings.content δ ^ k := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_sum, coverCount_eq_rat]
  simp only [Int.cast_pow]

/-- The sum of the `k`-th powers of the contents of the Young diagrams with `n` boxes is the
number of covers with `n` sheets and `k` branch points, divided by `n!`. -/
theorem sum_content_pow (n k : ℕ) :
    ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ k =
      (coverCount n k : ℚ) / (n.factorial : ℚ) := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [coverCount_eq_rat, mul_div_cancel_left₀ _ hn]

/-- **The second moment of the content.** The sum of the squared contents of the Young diagrams
with `n` boxes, which enters the `1/N²` coefficient of the torus partition function, is the
number of covers with `n` sheets and two branch points, divided by `n!`. -/
theorem sum_content_sq (n : ℕ) :
    ∑ δ ∈ diagrams n, (Strings.content δ : ℚ) ^ 2 =
      (coverCount n 2 : ℚ) / (n.factorial : ℚ) :=
  sum_content_pow n 2

/-- The number of covers with `n` sheets is divisible by `n!`. -/
theorem factorial_dvd_coverCount (n k : ℕ) : n.factorial ∣ coverCount n k :=
  Int.natCast_dvd_natCast.mp (Dvd.intro _ (coverCount_eq n k).symm)

/-! ## No branch points -/

/-- **No branch points.** The number of pairs of permutations of `n` sheets with
`a b a⁻¹ b⁻¹ = 1` is `n!` times the number of Young diagrams with `n` boxes. -/
theorem coverCount_zero (n : ℕ) : coverCount n 0 = n.factorial * (diagrams n).card := by
  have h := coverCount_eq n 0
  have hs : ∑ δ ∈ diagrams n, Strings.content δ ^ 0 = ((diagrams n).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun δ _ => by rw [pow_zero, Nat.cast_one]
  rw [hs] at h
  exact_mod_cast h

/-- The commuting pairs of permutations of `n` sheets number `n!` times the number of Young
diagrams with `n` boxes. This is the count of the covers without branch points, read through
`coverCount_zero_eq_card_commute`. -/
theorem card_commute_eq_factorial_mul_card_diagrams (n : ℕ) :
    Nat.card {p : Perm (Fin n) × Perm (Fin n) // Commute p.1 p.2} =
      n.factorial * (diagrams n).card :=
  (coverCount_zero_eq_card_commute n).symm.trans (coverCount_zero n)

/-- There are as many Young diagrams with `n` boxes as partitions of `n`: the parts of the
partition are the column heights of the diagram (`Strings.fiberEquiv`). -/
theorem card_diagrams_eq_card_partition (n : ℕ) :
    (diagrams n).card = Fintype.card (Nat.Partition n) := by
  have e1 : {δ : Strings.Diagram // δ ∈ diagrams n} ≃
      {δ : Strings.Diagram // Strings.size δ = n} :=
    Equiv.subtypeEquivRight fun _ => mem_diagrams
  have e2 : {δ : Strings.Diagram // Strings.size δ = n} ≃ Nat.Partition n := Strings.fiberEquiv n
  exact Finset.card_eq_of_equiv_fintype (e1.trans e2)

/-! ## An odd number of branch points -/

/-- The odd powers of the contents of the Young diagrams with `n` boxes add up to zero:
transposing a diagram keeps the number of boxes and reverses the sign of the content. -/
theorem sum_content_pow_odd (n : ℕ) {k : ℕ} (hk : Odd k) :
    ∑ δ ∈ diagrams n, Strings.content δ ^ k = 0 := by
  have hmem : ∀ δ ∈ diagrams n, Strings.transpose δ ∈ diagrams n := fun δ hδ =>
    mem_diagrams.mpr ((Strings.size_transpose δ).trans (mem_diagrams.mp hδ))
  have h : ∑ δ ∈ diagrams n, Strings.content δ ^ k =
      ∑ δ ∈ diagrams n, -(Strings.content δ ^ k) := by
    refine Finset.sum_nbij' Strings.transpose Strings.transpose hmem hmem
      (fun δ _ => Strings.transpose_transpose δ) (fun δ _ => Strings.transpose_transpose δ)
      fun δ _ => ?_
    have h1 : Strings.content δ ^ k = -(Strings.content (Strings.transpose δ) ^ k) := by
      rw [Strings.content_transpose, hk.neg_pow, neg_neg]
    exact h1
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- **An odd number of branch points.** There is no tuple `(a, b, τ₁, …, τₖ)` with `k` transpositions and
`a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1` when `k` is odd. -/
theorem coverCount_odd (n : ℕ) {k : ℕ} (hk : Odd k) : coverCount n k = 0 := by
  have h := coverCount_eq n k
  rw [sum_content_pow_odd n hk, mul_zero] at h
  exact_mod_cast h

/-! ## Two sheets, and no sheets -/

namespace BranchedCovers

/-- The diagram with `c` columns of height `a + 1` has `c (a + 1)` boxes. -/
theorem size_single (a c : ℕ) : Strings.size (Finsupp.single a c) = c * (a + 1) :=
  Finsupp.sum_single_index (zero_mul _)

/-- The empty diagram has content zero. -/
theorem content_empty : Strings.content 0 = 0 := by
  have hs : Strings.size 0 = 0 := Finsupp.sum_zero_index
  rw [Strings.content, hs, Finset.range_zero, Finset.sum_empty]

/-- A row of two boxes has content `0 + 1 = 1`. -/
theorem content_row_two : Strings.content (Finsupp.single 0 2) = 1 := by
  have hs : Strings.size (Finsupp.single 0 2) = 2 := (size_single 0 2).trans (by norm_num)
  have h2 : Strings.row 2 (Finsupp.single 0 2) 2 = 0 := Strings.row_of_le _ le_rfl
  have h1 : Strings.row 2 (Finsupp.single 0 2) 1 = 0 := by
    rw [Strings.row_succ _ (by norm_num : 1 < 2), h2,
      Finsupp.single_eq_of_ne (show (1 : ℕ) ≠ 0 by norm_num)]
  have h0 : Strings.row 2 (Finsupp.single 0 2) 0 = 2 := by
    rw [Strings.row_succ _ (by norm_num : 0 < 2), h1, Finsupp.single_eq_same]
  rw [Strings.content, hs]
  norm_num [Finset.sum_range_succ, h0, h1]

/-- A column of two boxes has content `0 - 1 = -1`. -/
theorem content_column_two : Strings.content (Finsupp.single 1 1) = -1 := by
  have hs : Strings.size (Finsupp.single 1 1) = 2 := (size_single 1 1).trans (by norm_num)
  have h2 : Strings.row 2 (Finsupp.single 1 1) 2 = 0 := Strings.row_of_le _ le_rfl
  have h1 : Strings.row 2 (Finsupp.single 1 1) 1 = 1 := by
    rw [Strings.row_succ _ (by norm_num : 1 < 2), h2, Finsupp.single_eq_same]
  have h0 : Strings.row 2 (Finsupp.single 1 1) 0 = 1 := by
    rw [Strings.row_succ _ (by norm_num : 0 < 2), h1,
      Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ 1 by norm_num)]
  rw [Strings.content, hs]
  norm_num [Finset.sum_range_succ, h0, h1]

/-- The row of two boxes and the column of two boxes are different diagrams. -/
theorem row_two_ne_column_two :
    (Finsupp.single 0 2 : Strings.Diagram) ≠ Finsupp.single 1 1 := by
  intro h
  have hc := congrArg Strings.content h
  rw [content_row_two, content_column_two] at hc
  omega

/-- The Young diagrams with two boxes are the row and the column. -/
theorem diagrams_two : diagrams 2 = {Finsupp.single 0 2, Finsupp.single 1 1} := by
  ext δ
  rw [mem_diagrams, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hf : Strings.Fits 2 δ := by
      have h0 := Strings.fits_size δ
      rwa [h] at h0
    have hs := Strings.size_fits hf
    rw [h, Finset.sum_range_succ, Finset.sum_range_one] at hs
    have hc : (δ 0 = 2 ∧ δ 1 = 0) ∨ (δ 0 = 0 ∧ δ 1 = 1) := by omega
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext j
      rcases Nat.lt_or_ge j 2 with hj | hj
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [h0, Finsupp.single_eq_same]
        · rw [h1, Finsupp.single_eq_of_ne (show (1 : ℕ) ≠ 0 by norm_num)]
      · rw [hf j hj, Finsupp.single_eq_of_ne (show j ≠ 0 by omega)]
    · right
      ext j
      rcases Nat.lt_or_ge j 2 with hj | hj
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [h0, Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ 1 by norm_num)]
        · rw [h1, Finsupp.single_eq_same]
      · rw [hf j hj, Finsupp.single_eq_of_ne (show j ≠ 1 by omega)]
  · rintro (h | h)
    · rw [h]
      exact (size_single 0 2).trans (by norm_num)
    · rw [h]
      exact (size_single 1 1).trans (by norm_num)

end BranchedCovers

/-- **Two sheets.** The number of tuples `(a, b, τ₁, …, τₖ)` of two permutations of two sheets and `k` transpositions
with `a b a⁻¹ b⁻¹ τ₁ ⋯ τₖ = 1` is `2 (1 + (-1)^k)`: four for even `k`, none for odd `k`. -/
theorem coverCount_two (k : ℕ) : (coverCount 2 k : ℤ) = 2 * (1 + (-1) ^ k) := by
  rw [coverCount_eq, BranchedCovers.diagrams_two,
    Finset.sum_pair BranchedCovers.row_two_ne_column_two, BranchedCovers.content_row_two,
    BranchedCovers.content_column_two, one_pow, Nat.factorial_two, Nat.cast_ofNat]

/-- **No sheets.** With no sheets there is one tuple when `k = 0` (the empty cover) and none
otherwise. -/
theorem coverCount_no_sheets (k : ℕ) : (coverCount 0 k : ℤ) = 0 ^ k := by
  rw [coverCount_eq, Spectrum.diagrams_zero, Finset.sum_singleton, BranchedCovers.content_empty,
    Nat.factorial_zero, Nat.cast_one, one_mul]

end
end Theory.EuclideanWord.Hurwitz
