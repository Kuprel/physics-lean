import math.TimeFlux
import math.SliceIntegral
import math.SliceLinear
import math.TimeEuclidean

/-!
# Vectors of ordinary products of time slices

Before ordering the times, the state norm controls the vector of a
product of spatial sections. This gives continuity even at a collision
of two times and at the reflection plane.
-/
namespace Theory.TimeLayers
open Filter Topology MeasureTheory Finset
open SectionDecay (Times Tests q)

open BulkPackets (Slab)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ}

def clamp (s : Times k) : Times k := fun i => max (s i) 0

def positive (k : ℕ) := {s : Times k | ∀ i, 0 ≤ s i}

theorem compact {F : Tests k} (h : ∀ i, Slab (F i)) :
    ∀ i, SliceIntegral.CompactTime (F i) := by
  intro i
  obtain ⟨C,d⟩ := h i
  refine ⟨C,by positivity,fun s p x => ?_⟩
  by_contra a
  obtain ⟨b,e⟩ := d (s,x) a
  exact p.not_ge ((abs_of_nonneg b).le.trans e)

end
end Theory.TimeLayers
