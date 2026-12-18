import math.ObservableReconstruction
import math.RegisterProbes
import math.EffectReadings
import math.SectorReadings
import math.PairRecords

/-!
# Calibrating registers with physical inputs

Choose a basis from the actual laboratory states. Compare only real
outcome probabilities on this finite list, with no input about which
products exist or how much they weigh. The tensor construction and the
normalization of a complete measurement then prepare every product
probe at unit weight in the reconstructed port convention.
-/
namespace Theory.MeasuredRegisters
noncomputable section
open scoped ComplexOrder
open Set StateCount ManyTables ManyBitPauli Laboratory Reconstruction CompleteReadouts
open ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone StateAutomorphisms

variable {F : ℕ → StateCount.System} (b : Sites F)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} {C : WeightedChart (F 2) S} {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)}

/-- Every one-site density is a physical preparation in the aligned chart. -/
theorem physical_site (ball : ⇑K '' S = unitBall 2) (aligned : RegisterModel.Aligned C K b)
    (k : ℕ) (a : BitMat) (ha : a ∈ densities (Fin 2)) :
    ∃ x ∈ (F 2).cone, (b k x).val = a := by
  let z : (quantumSystem 2).Space := ⟨a,(mem_span_iff _).mpr ha.1.isHermitian⟩
  have first : (blochChart.coords z).1 = 1 := by
    change (a 0 0 + a 1 1).re = 1
    have tr := ha.2
    rw [Matrix.trace,Fin.sum_univ_two] at tr
    exact (congrArg Complex.re tr).trans Complex.one_re
  obtain ⟨t,_,v,hv,eq⟩ := blochChart.image.subset ⟨z,ha.1,rfl⟩
  rw [eq] at first
  change t * 1 = 1 at first
  rw [mul_one] at first
  rw [first,one_smul] at eq
  obtain ⟨A,axis,_,read⟩ := aligned k
  obtain ⟨w,hw,hw'⟩ := axis.symm.subset (labels_ball.subset (mem_image_of_mem _ hv))
  obtain ⟨u,hu,hu'⟩ := ball.symm.subset hw
  obtain ⟨x,hx,hx'⟩ := C.image.symm.subset (show ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ S,
    ((1 : ℝ),u) = r • ((1 : ℝ),y) from ⟨1,zero_le_one,u,hu,(one_smul _ _).symm⟩)
  have same := read x u hx'
  rw [hu',hw',labels.symm_apply_apply,← eq] at same
  exact ⟨x,hx,congrArg Subtype.val (System.injective _ blochChart.faithful same)⟩
end
end Theory.MeasuredRegisters
