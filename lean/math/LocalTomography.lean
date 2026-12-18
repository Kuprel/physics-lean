import math.StateCount

/-! ## State Count -/

section
namespace Theory.StateCount

open Set Submodule
open scoped TensorProduct

noncomputable section

universe u

/-- **local tomography alone.** Separate measurements on the two parts, with their correlations,
give a table that tells weighted preparations of the pair apart. -/
structure LocalTomography (A B P : System) where
  table : P.Space →ₗ[ℝ] A.Space ⊗[ℝ] B.Space
  separates : InjOn table P.cone

end
end Theory.StateCount
end

namespace Theory.StateCount

open Set Submodule
open scoped TensorProduct

noncomputable section

universe u

/-- **Product preparations**, an assumption beside local tomography. Independent preparations of
the parts give a preparation of the pair whose table is the product. -/
def ProductPreparations {A B P : System} (T : LocalTomography A B P) : Prop :=
  ∀ a ∈ A.cone, ∀ b ∈ B.cone, ∃ z ∈ P.cone, T.table z = a ⊗ₜ[ℝ] b

/-- local tomography and product preparations together are the bundle `LocalTables`. -/
def LocalTomography.withProducts {A B P : System} (T : LocalTomography A B P)
    (h : ProductPreparations T) : LocalTables A B P :=
  ⟨T.table, T.separates, h⟩

/-- `count_multiplies` with local tomography and product preparations as two named hypotheses. -/
theorem count_multiplies_of_parts (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, ProductPreparations (h2 a b ha hb)) :
    Counting.CountMultiplies (K F) :=
  fun a b ha hb => ((h2 a b ha hb).withProducts (hprod a b ha hb)).count_product

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}

variable [FiniteDimensional ℝ V]

/-- `dimension_choices` with local tomography and product preparations as two named hypotheses. -/
theorem dimension_choices_of_parts (F : ℕ → System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTomography (F a) (F b) (F (a * b)))
    (hprod : ∀ a b ha hb, ProductPreparations (h2 a b ha hb))
    (h3 : ∀ n, 1 ≤ n → ProperFace (F n) (F (n + 1)))
    (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty) :
    ∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℝ V + 1 = 2 ^ r ∧ Module.finrank ℝ V = 2 ^ r - 1 :=
  dimension_choices F (fun a b ha hb => (h2 a b ha hb).withProducts (hprod a b ha hb)) h3 C hi

/-! ## A witness: classical probability -/

/-- **local tomography and product preparations can hold together.** For each pair of classical systems
the table of `classicalTables` is local tomography, and product preparations hold for it. -/
theorem classical_meets_parts (a b : ℕ) :
    ∃ T : LocalTomography (classicalSystem a) (classicalSystem b) (classicalSystem (a * b)),
      ProductPreparations T :=
  ⟨⟨(classicalTables a b).table, (classicalTables a b).separates⟩,
    (classicalTables a b).prepare⟩
end
end Theory.StateCount
