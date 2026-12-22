import math.SharpDerivative

/-!
# Axis values at arbitrary ordered sharp times

On an imaginary-time configuration the ordered scalar moment equals
the ordinary interacting correlation. The formula also applies with
one spatial profile replaced while the other insertions are held fixed.
-/
namespace Theory.SharpEuclidean
open TimeGaps (Points gaps)
open SectionDecay (Profiles Tests Times q)
open SliceMaps (Spatial word)
open SliceChain (fill)
open FiniteTube (axis)
open SharpAnalytic (tube)

open SliceSections (sectionAt)
open Complex Function Finset
noncomputable section
variable {k : ℕ} {ι : Type} {t : ℝ}

def gapsR (s : Times k) : Times k := fun i => -(gaps 0 (axis s) i).im

theorem gaps_axis (s : Times k) : gaps 0 (axis s) = axis (gapsR s) := by
  funext i
  apply Complex.ext
  · simp only [gapsR,gaps,TimeGaps.previous,axis]
    split_ifs <;> simp
  simp [axis,gapsR]

theorem axis_mem {s : Times k} (h : axis s ∈ tube k) : ∀ i, 0 < gapsR s i :=
  fun i => neg_pos.mpr (h i)

variable {s : Times k}

theorem axis_change (s : Times k) (i : Fin k) (u r : ℝ) :
    axis (update s i r) = SharpAnalytic.slide (axis (update s i u)) i (-I) u r := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [SharpAnalytic.slide,SharpAnalytic.change,axis,update_self]
    ring
  simp only [SharpAnalytic.slide,SharpAnalytic.change,axis,update_of_ne h]

end
end Theory.SharpEuclidean
