import math.OrderFactor

/-!
# Uniform estimates at a closing time gap

No power of the central gap enters these estimates. Strong continuity
of time evolution is enough at its real boundary.
-/
namespace Theory.OrderCut
open Complex Function Filter Topology
open SectionDecay (Times Profiles)

open scoped InnerProductSpace
noncomputable section
variable (c : OrderCut) {t : ℝ}

theorem central_cont : Continuous (fun p : Times c.size × ℝ => c.central p.1 p.2) := by
  unfold central
  fun_prop

end
end Theory.OrderCut
