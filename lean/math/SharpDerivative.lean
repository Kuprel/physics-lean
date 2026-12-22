import math.SharpAnalytic

/-!
# A moving test at one insertion

Changing a time and the spatial test at that time produces two terms.
For the second term joint continuity suffices, since the difference
quotient is placed entirely inside the multilinear slot.
-/
namespace Theory.SharpAnalytic
open TimeGaps (Points gaps)
open SectionDecay (Profiles Times)
open SliceMaps (Spatial)

open Filter Topology Complex Function
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {z : Points k}

def slide (z : Points k) (i : Fin k) (α : ℂ) (s r : ℝ) :=
  change z i (((r:ℂ)-s)*α)

@[simp] theorem slide_self (z : Points k) (i : Fin k) (α : ℂ) (s : ℝ) :
    slide z i α s s = z := by simp [slide]

theorem slide_cont (z : Points k) (i : Fin k) (α : ℂ) (s : ℝ) :
    Continuous (slide z i α s) :=
  (change_diff i).continuous.comp (continuous_const.prodMk
    ((continuous_ofReal.sub continuous_const).mul continuous_const))

end
end Theory.SharpAnalytic
