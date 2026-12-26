import math.EuclideanWordHurwitzDiagrams

/-!
# Branched covers of the torus: at least as many class functions as diagrams

The functions of a permutation of `n` sheets that are constant on conjugacy classes form a
vector space `classSpace n`. This file proves that its dimension is at least the number of Young
diagrams with `n` boxes (`Spectrum.card_diagrams_le_finrank`).

A diagram with `n` boxes is recorded by its numbers `δ j` of columns of height `j + 1`. Read the
columns of height at least two as cycles: this gives the multiset `cycleParts n δ` with `δ j`
entries `j + 1` for `1 ≤ j < n`. Its sum is at most `n` and its entries are at least two, so by
Mathlib's `Equiv.Perm.exists_with_cycleType_iff` some permutation of the `n` sheets has this
cycle type (`exists_perm_cycleParts`). Two diagrams with `n` boxes and the same multiset are equal
(`cycleParts_inj`), because the number of columns of height one is fixed by the number of boxes.
The cycle type is constant on conjugacy classes, so any function on the diagrams with `n` boxes
extends to a class function (`typeFun`). Hence evaluating class functions at one permutation per
diagram is a surjective linear map onto the functions on `diagrams n`.

The reverse inequality (there are no more conjugacy classes than diagrams) is not proved here; in
`EuclideanWordHurwitzSpectrumMap` it follows from the injectivity of the coefficient map.
-/
namespace Theory.EuclideanWord.Hurwitz
noncomputable section
set_option autoImplicit false
open Equiv Finset

namespace Spectrum

/-! ## The cycle type of a diagram -/

/-- The cycle lengths at least two attached to a diagram: `δ j` cycles of length `j + 1` for each
`1 ≤ j < n`. Columns of height one are fixed points and are not listed, as in Mathlib's
`Equiv.Perm.cycleType`. -/
def cycleParts (n : ℕ) (δ : Strings.Diagram) : Multiset ℕ :=
  ∑ j ∈ Ico 1 n, Multiset.replicate (δ j) (j + 1)

/-- The length `j + 1` occurs `δ j` times among the cycle lengths, for `1 ≤ j < n`. -/
theorem count_cycleParts (n : ℕ) (δ : Strings.Diagram) {j : ℕ} (hj : j ∈ Ico 1 n) :
    Multiset.count (j + 1) (cycleParts n δ) = δ j := by
  rw [cycleParts, Multiset.count_sum', Finset.sum_eq_single j]
  · rw [Multiset.count_replicate, ite_eq_left rfl]
  · intro b _ hb
    rw [Multiset.count_replicate, ite_eq_right (by omega)]
  · intro h
    exact absurd hj h

/-- The cycle lengths add up to the number of boxes in the columns of height `2` to `n`. -/
theorem sum_cycleParts (n : ℕ) (δ : Strings.Diagram) :
    (cycleParts n δ).sum = ∑ j ∈ Ico 1 n, δ j * (j + 1) := by
  have h1 : (∑ j ∈ Ico 1 n, Multiset.replicate (δ j) (j + 1)).sum =
      ∑ j ∈ Ico 1 n, (Multiset.replicate (δ j) (j + 1)).sum :=
    map_sum Multiset.sumAddMonoidHom _ (Ico 1 n)
  rw [cycleParts, h1]
  exact Finset.sum_congr rfl fun j _ => by rw [Multiset.sum_replicate, smul_eq_mul]

/-- The cycle lengths of a diagram with `n` boxes add up to at most `n`. -/
theorem sum_cycleParts_le {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    (cycleParts n δ).sum ≤ n := by
  have h2 : ∑ j ∈ range n, δ j * (j + 1) = n := by
    rw [← Strings.size_fits (fits_of_size_eq h), h]
  rw [sum_cycleParts]
  calc ∑ j ∈ Ico 1 n, δ j * (j + 1) ≤ ∑ j ∈ range n, δ j * (j + 1) :=
        Finset.sum_le_sum_of_subset fun j hj =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    _ = n := h2

/-- Every listed cycle length is at least two. -/
theorem two_le_of_mem_cycleParts {n : ℕ} {δ : Strings.Diagram} {a : ℕ}
    (ha : a ∈ cycleParts n δ) : 2 ≤ a := by
  rw [cycleParts, Multiset.mem_sum] at ha
  obtain ⟨j, hj, haj⟩ := ha
  have h1 := Multiset.eq_of_mem_replicate haj
  have h2 := (Finset.mem_Ico.mp hj).1
  omega

/-- Two diagrams with `n` boxes and the same cycle lengths are equal. -/
theorem cycleParts_inj {n : ℕ} {δ δ' : Strings.Diagram} (h : Strings.size δ = n)
    (h' : Strings.size δ' = n) (he : cycleParts n δ = cycleParts n δ') : δ = δ' := by
  have hf := fits_of_size_eq h
  have hf' := fits_of_size_eq h'
  have hpos : ∀ j ∈ Ico 1 n, δ j = δ' j := fun j hj => by
    rw [← count_cycleParts n δ hj, he, count_cycleParts n δ' hj]
  ext j
  by_cases hj : j ∈ Ico 1 n
  · exact hpos j hj
  · by_cases hjn : n ≤ j
    · rw [hf j hjn, hf' j hjn]
    · have hj0 : j = 0 := by
        rw [Finset.mem_Ico] at hj
        omega
      have hn : 0 < n := by omega
      have s1 := Strings.size_fits hf
      have s2 := Strings.size_fits hf'
      rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn] at s1
      rw [h', Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn] at s2
      have s3 : ∑ k ∈ Ico (0 + 1) n, δ k * (k + 1) = ∑ k ∈ Ico (0 + 1) n, δ' k * (k + 1) :=
        Finset.sum_congr rfl fun k hk => by rw [hpos k hk]
      rw [hj0]
      omega

/-- Some permutation of the `n` sheets has the cycle lengths of a given diagram with `n`
boxes. -/
theorem exists_perm_cycleParts {n : ℕ} {δ : Strings.Diagram} (h : Strings.size δ = n) :
    ∃ σ : Perm (Fin n), σ.cycleType = cycleParts n δ := by
  refine (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨?_, fun a ha =>
    two_le_of_mem_cycleParts ha⟩
  rw [Fintype.card_fin]
  exact sum_cycleParts_le h

/-! ## Class functions from functions on diagrams -/

/-- A permutation with the cycle lengths of the diagram. -/
def rep (n : ℕ) (δ : ↥(diagrams n)) : Perm (Fin n) :=
  Classical.choose (exists_perm_cycleParts (mem_diagrams.mp δ.2))

/-- The chosen permutation has the cycle lengths of the diagram. -/
theorem cycleType_rep (n : ℕ) (δ : ↥(diagrams n)) :
    (rep n δ).cycleType = cycleParts n δ.1 :=
  Classical.choose_spec (exists_perm_cycleParts (mem_diagrams.mp δ.2))

/-- The function of a permutation that takes the value `g δ` on the permutations with the cycle
lengths of the diagram `δ`. -/
def typeFun (n : ℕ) (g : ↥(diagrams n) → ℚ) (σ : Perm (Fin n)) : ℚ :=
  ∑ δ : ↥(diagrams n), if σ.cycleType = cycleParts n δ.1 then g δ else 0

/-- `typeFun n g` is constant on conjugacy classes. -/
theorem typeFun_mem (n : ℕ) (g : ↥(diagrams n) → ℚ) : typeFun n g ∈ classSpace n := by
  rw [mem_classSpace]
  intro σ π
  rw [typeFun, typeFun, Equiv.Perm.cycleType_conj]

/-- `typeFun n g` takes the value `g δ'` at the chosen permutation of the diagram `δ'`. -/
theorem typeFun_rep (n : ℕ) (g : ↥(diagrams n) → ℚ) (δ' : ↥(diagrams n)) :
    typeFun n g (rep n δ') = g δ' := by
  rw [typeFun, Finset.sum_eq_single δ']
  · rw [ite_eq_left (cycleType_rep n δ')]
  · intro δ _ hne
    refine ite_eq_right fun heq => hne (Subtype.ext ?_)
    exact (cycleParts_inj (mem_diagrams.mp δ'.2) (mem_diagrams.mp δ.2)
      ((cycleType_rep n δ').symm.trans heq)).symm
  · intro h
    exact absurd (Finset.mem_univ δ') h

/-- Evaluation of a class function at one permutation for each diagram with `n` boxes. -/
def evalRep (n : ℕ) : classSpace n →ₗ[ℚ] (↥(diagrams n) → ℚ) where
  toFun φ δ := (φ : Perm (Fin n) → ℚ) (rep n δ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `evalRep` at a diagram. -/
theorem evalRep_apply (n : ℕ) (φ : classSpace n) (δ : ↥(diagrams n)) :
    evalRep n φ δ = (φ : Perm (Fin n) → ℚ) (rep n δ) :=
  rfl

/-- Every function on the diagrams with `n` boxes is obtained from a class function. -/
theorem evalRep_surjective (n : ℕ) : Function.Surjective (evalRep n) := fun g =>
  ⟨⟨typeFun n g, typeFun_mem n g⟩, funext fun δ =>
    (evalRep_apply n ⟨typeFun n g, typeFun_mem n g⟩ δ).trans (typeFun_rep n g δ)⟩

/-- The space of class functions on the permutations of `n` sheets has dimension at least the
number of Young diagrams with `n` boxes. -/
theorem card_diagrams_le_finrank (n : ℕ) :
    (diagrams n).card ≤ Module.finrank ℚ (classSpace n) := by
  have h1 := LinearMap.finrank_le_finrank_of_surjective (evalRep_surjective n)
  rwa [Module.finrank_pi, Fintype.card_coe] at h1

end Spectrum

end
end Theory.EuclideanWord.Hurwitz
