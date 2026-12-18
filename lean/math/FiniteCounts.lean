import math.PartOnePremises
import math.LocalTomography

namespace Theory.PartOnePremises

open Set Metric Symmetries

noncomputable section

section Bit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

/-- **The count of Step 3 with finite state geometry as Lean states it.** As
`StateCount.dimension_choices_of_parts`, with the interior of the normalized bit read from
`FiniteShape`. -/
theorem dimension_choices_of_finite_shape (F : ℕ → StateCount.System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb))
    (h3 : ∀ n, 1 ≤ n → StateCount.ProperFace (F n) (F (n + 1)))
    (C : StateCount.WeightedChart (F 2) S) (finiteShape : FiniteShape S) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  StateCount.dimension_choices_of_parts F h2 hprod h3 C finiteShape.2
end Bit

/-! ## The classical bit -/

/-- **The hypotheses of `dimension_choices_of_finite_shape` can hold together.** Classical probability,
with the segment as its bit, meets local tomography (`h2`) with product preparations for that same `h2`,
the proper faces of the subspace conditions, the weight chart, and finite state geometry, all at once. -/
theorem count_hypotheses_can_hold :
    ∃ h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (StateCount.classicalSystem a)
        (StateCount.classicalSystem b) (StateCount.classicalSystem (a * b)),
      (∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb)) ∧
      (∀ n, 1 ≤ n → Nonempty (StateCount.ProperFace (StateCount.classicalSystem n)
        (StateCount.classicalSystem (n + 1)))) ∧
      Nonempty (StateCount.WeightedChart (StateCount.classicalSystem 2) (Icc (0 : ℝ) 1)) ∧
      FiniteShape (Icc (0 : ℝ) 1) := by
  obtain ⟨-, h3, hC, -⟩ := StateCount.classical_meets_count_hypotheses
  exact ⟨fun a b _ _ => (StateCount.classical_meets_parts a b).choose,
    fun a b _ _ => (StateCount.classical_meets_parts a b).choose_spec, h3, hC,
    segment_finiteShape⟩

/-! ## local tomography and the counts of real and quaternion quantum theory -/

/-- local tomography alone bounds the count of a pair by the product of the counts of its parts: the table
of local statistics tells weighted preparations apart, so it is one to one on their span. -/
theorem count_le_of_tomography {A B P : StateCount.System} (T : StateCount.LocalTomography A B P) :
    P.count ≤ A.count * B.count := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (StateCount.System.injective T.table T.separates)
  rwa [Module.finrank_tensorProduct] at h

/-- **Real counts break local tomography itself.** No family of systems whose `N`-level member spans
`N (N + 1) / 2` dimensions meets `StateCount.LocalTomography` for two bits: the pair would
need 10 numbers, and local tables supply only `3 * 3 = 9`. -/
theorem real_counts_break_tomography (F : ℕ → StateCount.System)
    (hF : ∀ N, 1 ≤ N → (F N).count = Counting.Kreal N)
    (h2 : StateCount.LocalTomography (F 2) (F 2) (F 4)) : False := by
  have h := count_le_of_tomography h2
  rw [hF 4 (by norm_num), hF 2 (by norm_num)] at h
  revert h
  decide

/-- **Quaternion counts break local tomography with product preparations.** Two quaternion bits have 28
numbers, but local tomography together with independent preparations of the parts asks for `6 * 6 = 36`.
local tomography alone does not exclude them: 28 is below 36. -/
theorem quaternion_counts_break_products (F : ℕ → StateCount.System)
    (hF : ∀ N, 1 ≤ N → (F N).count = Counting.Kquaternion N)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → StateCount.LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, StateCount.ProductPreparations (h2 a b ha hb)) : False := by
  have h : (F 4).count = (F 2).count * (F 2).count :=
    ((h2 2 2 (by norm_num) (by norm_num)).withProducts
      (hprod 2 2 (by norm_num) (by norm_num))).count_product
  rw [hF 4 (by norm_num), hF 2 (by norm_num)] at h
  revert h
  decide
end
end Theory.PartOnePremises
