import math.PairReadout
import math.OrderedLaboratories

/-!
# From the recorded bit outcomes to the weighted agreement face

Calibrate probabilities on independently prepared pairs. The recorded
joint table then determines the disagreement test everywhere, including
on correlated preparations. The pair weight and preservation of weight
on the embedded bit follow from the same product data.
-/
namespace Theory.CalibratedPair
noncomputable section
open Set StateCount Reconstruction CompleteReadouts
open PairTables WeightedReachability
open scoped TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}

local notation "one" => AffineMap.const ℝ V (1:ℝ)

theorem pure_of_unique (e : V →ᵃ[ℝ] ℝ) (valid : ∀ v ∈ S, 0 ≤ e v ∧ e v ≤ 1)
    {a : V} (ha : a ∈ S) (yes : e a = 1) (single : {v ∈ S | e v = 1}.Subsingleton) :
    a ∈ S.extremePoints ℝ := by
  refine ⟨ha,?_⟩
  intro u hu v hv h
  have seg : e a ∈ openSegment ℝ (e u) (e v) := by
    rw [← image_openSegment]
    exact mem_image_of_mem _ h
  obtain ⟨r,s,hr,hs,sum,eq⟩ := seg
  simp only [smul_eq_mul,yes] at eq
  have eu : e u = 1 := by
    by_contra ne
    have lt := mul_lt_mul_of_pos_left ((valid u hu).2.lt_of_ne ne) hr
    have le := mul_le_mul_of_nonneg_left (valid v hv).2 hs.le
    linarith
  exact single ⟨hu,eu⟩ ⟨ha,yes⟩
end
end Theory.CalibratedPair
