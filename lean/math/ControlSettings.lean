import math.OperationalProperties

namespace Theory
open ModelOperations

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- Grouping on binary records. The certain event and the other outcome of
every binary test are available. -/
def BinaryTests (u : Module.Dual ℝ V) : Prop :=
  u ∈ O.effects ∧ ∀ e ∈ O.effects, u - e ∈ O.effects

end

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- A sufficient model of settings presenting the same controls.
Different settings may implement the same physical transformation. -/
structure CompactSettings [TopologicalSpace G] (ρ : G →* (V →L[ℝ] V)) : Prop where
  group : IsTopologicalGroup G
  compact : CompactSpace G
  nearby : LocallyPathConnectedSpace G
  action : Continuous ρ

end Theory
