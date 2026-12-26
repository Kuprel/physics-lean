import math.EuclideanWordHurwitzClass
import math.EuclideanWordTorusContent

/-!
# Branched covers of the torus: the Young diagrams with `n` boxes

The count of the covers of the torus by `n` sheets is a sum over the Young diagrams with `n`
boxes. This file collects what is needed about those diagrams, in the encoding of
`Strings.Diagram` (a diagram is recorded by its numbers of columns of each height).

* `diagrams n` is the finite set of the diagrams with `n` boxes (`mem_diagrams`). With no boxes
  it has the empty diagram as its only element (`Spectrum.diagrams_zero`).
* A diagram with rows `r₀ ≥ r₁ ≥ …` has the exponent vector `Spectrum.exponent n δ`,
  `i ↦ rᵢ + (n - 1 - i)` for `i < n`. It is strictly decreasing (`exponent_strictAnti`), its
  entries add up to `0 + 1 + ⋯ + (n - 1) + n` (`exponent_degree`), it determines the diagram
  (`exponent_inj`), and every strictly decreasing vector of `n` natural numbers with that sum is
  the exponent vector of a diagram with `n` boxes (`exists_exponent`).
* The content of the diagram is read off from the exponent vector:
  `c(δ) = (∑ᵢ αᵢ² - shift n n) / 2` (`content_eq_exponent`), where `shift` is the constant of the
  cut-and-join identity in `EuclideanWordHurwitz`.

These exponent vectors are the exponents of the leading monomials of the Vandermonde product
times a Schur polynomial. Schur polynomials and characters are not used or mentioned in the
proofs. Nothing about permutations is proved in this file.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Finset

/-- The Young diagrams with `n` boxes, as a finite set. A diagram is recorded by its numbers of
columns of each height, as in `Strings.Diagram`. -/
def diagrams (n : ℕ) : Finset Strings.Diagram :=
  ((range n).finsupp fun _ => range (n + 1)).filter fun δ => Strings.size δ = n

/-- `diagrams n` contains exactly the diagrams with `n` boxes. -/
theorem mem_diagrams {n : ℕ} {δ : Strings.Diagram} : δ ∈ diagrams n ↔ Strings.size δ = n := by
  rw [diagrams, Finset.mem_filter, Finset.mem_finsupp_iff]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, fun i _ => ?_⟩, h⟩⟩
  · have hf := Strings.fits_size δ
    rw [h] at hf
    exact Strings.support_fits hf
  · refine Finset.mem_range.mpr ?_
    by_cases h0 : δ i = 0
    · omega
    · have hle : δ i * (i + 1) ≤ Strings.size δ :=
        Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0)
      have h1 : δ i ≤ δ i * (i + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
      omega

namespace Spectrum

/-- A diagram with `n` boxes has at most `n` rows. -/
theorem fits_of_size_eq {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    Strings.Fits n δ := by
  have hf := Strings.fits_size δ
  rwa [h] at hf

/-- With no boxes there is exactly one diagram, the empty one. -/
theorem diagrams_zero : diagrams 0 = {0} := by
  ext δ
  rw [mem_diagrams, Finset.mem_singleton]
  constructor
  · intro h
    ext j
    exact fits_of_size_eq h j (Nat.zero_le j)
  · intro h
    rw [h]
    exact Finsupp.sum_zero_index

/-! ## The exponent vector of a diagram -/

/-- The exponent vector of a diagram with rows `r₀ ≥ r₁ ≥ …` in `n` variables:
`i ↦ rᵢ + (n - 1 - i)`. -/
def exponent (n : ℕ) (δ : Strings.Diagram) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n => Strings.row n δ i + (n - 1 - (i : ℕ))

/-- The entries of the exponent vector. -/
theorem exponent_apply (n : ℕ) (δ : Strings.Diagram) (i : Fin n) :
    exponent n δ i = Strings.row n δ i + (n - 1 - (i : ℕ)) :=
  rfl

/-- The exponent vector is strictly decreasing. -/
theorem exponent_strictAnti (n : ℕ) (δ : Strings.Diagram) : StrictAnti (exponent n δ) := by
  intro i j hij
  rw [exponent_apply, exponent_apply]
  have h1 := Strings.row_anti n δ (Fin.lt_def.mp hij).le
  have h2 := Fin.lt_def.mp hij
  have h3 := j.isLt
  omega

/-- The entries of the exponent vector of a diagram with `n` boxes add up to
`0 + 1 + ⋯ + (n - 1) + n`. -/
theorem exponent_degree {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    ∑ i, exponent n δ i = (∑ i : Fin n, (n - 1 - (i : ℕ))) + n := by
  have hs : ∑ i : Fin n, Strings.row n δ i = n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Strings.row n δ i) n,
      Strings.rows_size (fits_of_size_eq h), h]
  have he : ∑ i, exponent n δ i = ∑ i : Fin n, (Strings.row n δ i + (n - 1 - (i : ℕ))) :=
    Finset.sum_congr rfl fun i _ => exponent_apply n δ i
  rw [he, Finset.sum_add_distrib, hs, add_comm]

/-- Two diagrams with `n` boxes and the same exponent vector are equal. -/
theorem exponent_inj {n : ℕ} {δ δ' : Strings.Diagram} (h : Strings.size δ = n)
    (h' : Strings.size δ' = n) (he : exponent n δ = exponent n δ') : δ = δ' := by
  refine Strings.diagram_eq_of_rows (fits_of_size_eq h) (fits_of_size_eq h') fun i => ?_
  by_cases hi : i < n
  · have h1 := DFunLike.congr_fun he ⟨i, hi⟩
    rw [exponent_apply, exponent_apply] at h1
    exact Nat.add_right_cancel h1
  · rw [Strings.row_of_le δ (not_lt.mp hi), Strings.row_of_le δ' (not_lt.mp hi)]

/-! ## Every strictly decreasing vector of the right degree comes from a diagram -/

/-- The row lengths read off from an exponent vector: `αᵢ - (n - 1 - i)` for `i < n`, and zero
from `n` on. -/
def exponentRows (n : ℕ) (α : Fin n →₀ ℕ) (i : ℕ) : ℤ :=
  if h : i < n then (α ⟨i, h⟩ : ℤ) - ((n - 1 - i : ℕ) : ℤ) else 0

/-- The row lengths read off from an exponent vector, at the places below `n`. -/
theorem exponentRows_lt {n : ℕ} (α : Fin n →₀ ℕ) {i : ℕ} (h : i < n) :
    exponentRows n α i = (α ⟨i, h⟩ : ℤ) - ((n - 1 - i : ℕ) : ℤ) :=
  dite_eq_left h

/-- The row lengths read off from an exponent vector are zero from `n` on. -/
theorem exponentRows_ge {n : ℕ} (α : Fin n →₀ ℕ) {i : ℕ} (h : n ≤ i) :
    exponentRows n α i = 0 :=
  dite_eq_right (not_lt.mpr h)

/-- For a strictly decreasing exponent vector the row lengths are weakly decreasing, down to
zero at `n`. -/
theorem exponentRows_succ_le {n : ℕ} {α : Fin n →₀ ℕ} (hα : StrictAnti α) {j : ℕ}
    (hj : j < n) : exponentRows n α (j + 1) ≤ exponentRows n α j := by
  rw [exponentRows_lt α hj]
  by_cases hj1 : j + 1 < n
  · rw [exponentRows_lt α hj1]
    have h := hα (show (⟨j, hj⟩ : Fin n) < ⟨j + 1, hj1⟩ from Fin.mk_lt_mk.mpr (Nat.lt_add_one j))
    omega
  · rw [exponentRows_ge α (not_lt.mp hj1)]
    omega

/-- Every strictly decreasing vector of `n` natural numbers whose entries add up to
`0 + 1 + ⋯ + (n - 1) + n` is the exponent vector of a diagram with `n` boxes. -/
theorem exists_exponent {n : ℕ} {α : Fin n →₀ ℕ} (hα : StrictAnti α)
    (hd : ∑ i, α i = (∑ i : Fin n, (n - 1 - (i : ℕ))) + n) :
    ∃ δ ∈ diagrams n, exponent n δ = α := by
  have hrow : ∀ i : Fin n,
      (Strings.row n (Strings.diffs n (exponentRows n α)) i : ℤ) =
        (α i : ℤ) - ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by
    intro i
    rw [Strings.row_diffs (exponentRows n α) (fun j _ hj => exponentRows_succ_le hα hj)
      i.isLt.le, exponentRows_ge α le_rfl, sub_zero, exponentRows_lt α i.isLt, Fin.eta]
  have hexp : ∀ i : Fin n, exponent n (Strings.diffs n (exponentRows n α)) i = α i := by
    intro i
    have h := hrow i
    rw [exponent_apply]
    omega
  have hsum : ∑ i : Fin n, (Strings.row n (Strings.diffs n (exponentRows n α)) i +
      (n - 1 - (i : ℕ))) = (∑ i : Fin n, (n - 1 - (i : ℕ))) + n := by
    rw [← hd]
    exact Finset.sum_congr rfl fun i _ => (exponent_apply n _ i).symm.trans (hexp i)
  have hsize : Strings.size (Strings.diffs n (exponentRows n α)) = n := by
    rw [← Strings.rows_size (Strings.diffs_fits n (exponentRows n α)),
      ← Fin.sum_univ_eq_sum_range
        (fun i => Strings.row n (Strings.diffs n (exponentRows n α)) i) n]
    rw [Finset.sum_add_distrib] at hsum
    omega
  exact ⟨_, mem_diagrams.mpr hsize, Finsupp.ext hexp⟩

/-! ## The content from the exponent vector -/

/-- Twice the content as a sum over the rows: `2 c(δ) = ∑ᵢ rᵢ (rᵢ - 1 - 2 i)`. -/
theorem two_mul_content {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    2 * Strings.content δ =
      ∑ i ∈ range n, (Strings.row n δ i : ℤ) * ((Strings.row n δ i : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [Strings.content, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Strings.two_mul_sum_range _ _

/-- Twice the content of a diagram with `n` boxes, from its exponent vector `α`:
`2 c(δ) = ∑ᵢ αᵢ² - ∑_{j<n} j² - (2n - 1) n`. -/
theorem two_mul_content_eq {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    2 * Strings.content δ = ∑ i : Fin n, ((exponent n δ i : ℕ) : ℤ) ^ 2 -
      ∑ j ∈ range n, (j : ℤ) ^ 2 - (2 * (n : ℤ) - 1) * n := by
  have hs : ∑ i ∈ range n, (Strings.row n δ i : ℤ) = n := by
    have h1 := Strings.rows_size_int (fits_of_size_eq h)
    rw [h] at h1
    exact h1
  have hc := two_mul_content h
  have hr : ∑ i ∈ range n, ((n - 1 - i : ℕ) : ℤ) ^ 2 = ∑ j ∈ range n, (j : ℤ) ^ 2 :=
    Finset.sum_range_reflect (fun j => (j : ℤ) ^ 2) n
  have he : ∑ i : Fin n, ((exponent n δ i : ℕ) : ℤ) ^ 2 =
      ∑ i ∈ range n, ((Strings.row n δ i : ℤ) * ((Strings.row n δ i : ℤ) - 1 - 2 * (i : ℤ)) +
        (2 * (n : ℤ) - 1) * (Strings.row n δ i : ℤ) + ((n - 1 - i : ℕ) : ℤ) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (Strings.row n δ i : ℤ) *
      ((Strings.row n δ i : ℤ) - 1 - 2 * (i : ℤ)) + (2 * (n : ℤ) - 1) * (Strings.row n δ i : ℤ) +
      ((n - 1 - i : ℕ) : ℤ) ^ 2) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - ((i : ℕ) : ℤ) := by
      have hlt := i.isLt
      omega
    show ((exponent n δ i : ℕ) : ℤ) ^ 2 = (Strings.row n δ i : ℤ) *
      ((Strings.row n δ i : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) +
      (2 * (n : ℤ) - 1) * (Strings.row n δ i : ℤ) + ((n - 1 - (i : ℕ) : ℕ) : ℤ) ^ 2
    rw [exponent_apply, Nat.cast_add, hi]
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hr, hc]
  ring

/-- The content of a diagram with `n` boxes, from its exponent vector `α`:
`c(δ) = (∑ᵢ αᵢ² - shift n n) / 2`. This is the eigenvalue of the operator `(euler - shift)/2`
of the cut-and-join identity on the monomial `x^α`. -/
theorem content_eq_exponent {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    (Strings.content δ : ℚ) =
      (1 / 2 : ℚ) * (∑ i : Fin n, ((exponent n δ i : ℕ) : ℚ) ^ 2 - shift n n) := by
  have h1 := congrArg (fun z : ℤ => (z : ℚ)) (two_mul_content_eq h)
  push_cast at h1
  rw [shift]
  linarith

end Spectrum

end
end Theory.EuclideanWord.Hurwitz
