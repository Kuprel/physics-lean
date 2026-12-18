import math.BitGeometry
import physics.OperationalConsequences

namespace Theory.BitGeometry
noncomputable section
open StateFromTests Axioms ModelOperations Symmetries Set

variable {S B J T U : Type*} (E : Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- A1 transfers from any laboratory implementing these readings.
State labels need only enumerate the same probability tables. -/
theorem mixtures_of_readout {V : Type*} [AddCommGroup V] [Module ℝ V]
    (O : Operations V) (r : V →ₗ[ℝ] (U → ℝ)) (same : r '' O.states = range E.bit)
    (h1 : A1 O) : A1 (tables E) := by
  change Convex ℝ (range E.bit)
  rw [← same]
  exact Convex.linear_image h1 r

theorem compact (h8 : Axioms.A6 E tests) : IsCompact (range (coords E tests)) := by
  have sub : range (coords E tests) ⊆ Icc (0 : Fin n → ℝ) 1 := by
    rintro _ ⟨b,rfl⟩
    exact ⟨fun i => (E.probBit b (tests i)).1,fun i => (E.probBit b (tests i)).2⟩
  exact isCompact_Icc.of_isClosed_subset (isSeqClosed_iff_isClosed.mp h8) sub

theorem convex (h1 : A1 (tables E)) : Convex ℝ (range (coords E tests)) := by
  rw [← projection]
  exact Convex.linear_image h1 (select tests)

/-- The existence of bit preparations follows from BitCoordinates. -/
theorem geometry (h1 : A1 (tables E)) (h7 : Axioms.BitCoordinates E tests)
    (h8 : Axioms.A6 E tests) :
    Function.Injective (coords E tests) ∧ IsCompact (range (coords E tests)) ∧
    Convex ℝ (range (coords E tests)) ∧
    (intrinsicInterior ℝ (range (coords E tests))).Nonempty :=
  let _ := h7.2
  ⟨h7.1, compact E tests h8, convex E tests h1,
    (range_nonempty _).intrinsicInterior (convex E tests h1)⟩

/-- Without BitCoordinates the interior criterion also covers the empty model. -/
theorem interior_iff (h1 : A1 (tables E)) :
    (intrinsicInterior ℝ (range (coords E tests))).Nonempty ↔ Nonempty B := by
  rw [intrinsicInterior_nonempty (convex E tests h1)]
  exact ⟨fun ⟨_,b,_⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨_,mem_range_self b⟩⟩

theorem chart (h1 : A1 (tables E)) (h7 : Axioms.BitCoordinates E tests)
    (h8 : Axioms.A6 E tests) :
    Function.Injective (points E tests) ∧
    ∃ (D : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (a : D →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      Function.Injective a ∧ range a = (affineSpan ℝ (range (points E tests)) : Set _) ∧
      a '' (a ⁻¹' range (points E tests)) = range (points E tests) ∧
      Convex ℝ (a ⁻¹' range (points E tests)) ∧ FiniteShape (a ⁻¹' range (points E tests)) := by
  letI := h7.2
  refine ⟨(euclidean n).injective.comp h7.1,reduce (range_nonempty _) ?_ ?_⟩
  · rw [points,Set.range_comp]
    exact (compact E tests h8).image (euclidean n).continuous_of_finiteDimensional
  · rw [points,Set.range_comp]
    exact (convex E tests h1).linear_image (euclidean n).toLinearMap
end
end Theory.BitGeometry
