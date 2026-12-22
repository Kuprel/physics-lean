import math.OrderKernel

/-!
# Restricting a word to either of the two time orders

Velocity is constant across the chosen pair, so the indicator is
constant along the complex direction used to obtain the boundary.
Uniform estimates allow the central depth to vanish with the others.
-/
namespace Theory.OrderCut
open Filter Topology Function MeasureTheory Set
open SectionDecay (Times Profiles Tests q)
open TimeKernel (J)

noncomputable section
variable (c : OrderCut) {t y : ℝ}

def window (b : Bool) : Set (Times c.size) :=
  if b then c.region else TimeOrder.before c.j c.i

theorem window_meas (b : Bool) : MeasurableSet (c.window b) := by
  cases b <;> exact TimeOrder.measurable _ _

theorem window_shift (b : Bool) (t : Times c.size) (x : ℝ) :
    t + x • c.velocity ∈ c.window b ↔ t ∈ c.window b := by
  cases b
  · change t c.j + x*c.velocity c.j < t c.i + x*c.velocity c.i ↔ t c.j < t c.i
    rw [c.adjacent,add_lt_add_iff_right]
  exact c.stable t x

theorem window_flip (t : Times c.size) :
    t ∘ c.flip ∈ c.window false ↔ t ∈ c.window true := by
  change t (c.flip c.j) < t (c.flip c.i) ↔ t c.i < t c.j
  rw [c.flip_i,c.flip_j]

end
end Theory.OrderCut
