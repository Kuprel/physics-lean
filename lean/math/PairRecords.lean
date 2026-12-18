import math.CalibratedPair

/-!
# Pair calibration on a finite set of actual preparations

A spanning list can be chosen from the physical pair states, without
assuming normalized product states exist. Match the four joint cells to
local tomography just on this list. Linearity then fixes the weight everywhere.
Independent preparations in the cone give physical products with the
required probabilities.
-/
namespace Theory.Laboratory
noncomputable section
open StateCount WeightedReachability

variable {A : System} (w : Apart.Weight A)

def preparationBasis : Module.Basis (Fin (Module.finrank ℝ A.Space)) ℝ A.Space :=
  let b := Module.Basis.ofSpan (base_spans w).ge
  b.reindex (b.indexEquiv (Module.finBasis ℝ A.Space))

theorem preparationBasis_mem (i) : preparationBasis w i ∈ Apart.base w := by
  unfold preparationBasis
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset (base_spans w).ge (Set.mem_range_self _)
end
end Theory.Laboratory
