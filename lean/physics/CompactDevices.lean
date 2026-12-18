import math.ControlExamples
import physics.Axioms

/-!
# Inverse devices and closed controls

Here closure must concern the transformations of the very system
whose inverses are sought. Closure for a bit alone says nothing
about closure of the pair devices.
-/
namespace Theory.Axioms
open Set ModelOperations CompactDevices ControlExamples

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]
  {ρ : G →* (V →L[ℝ] V)}

theorem ClosedControls.of_compact [TopologicalSpace G] [CompactSpace G] (cont : Continuous ρ) :
    ClosedControls ρ :=
  compact_parameters cont

theorem ClosedControls.of_settings [TopologicalSpace G] (h : CompactSettings ρ) : ClosedControls ρ := by
  let := h.compact
  exact ClosedControls.of_compact h.action

theorem nonclosed_controls : ¬ ClosedControls scales :=
  scales_nonclosed

theorem ClosedControls.inverse_of_closed [FiniteDimensional ℝ V] {O : Operations V}
    (compact : IsCompact O.states) (span : Submodule.span ℝ O.states = ⊤)
    (closed : A12 (realization '' (O.changes : Set (Module.End ℝ V)))) :
    ModelOperations.Reversible O :=
  CompactDevices.inverse_of_closed O compact span closed

theorem ClosedControls.inverse_of_compact_settings [FiniteDimensional ℝ V] {O : Operations V}
    [TopologicalSpace G] [CompactSpace G]
    (compact : IsCompact O.states) (span : Submodule.span ℝ O.states = ⊤)
    (actual : realization '' (O.changes : Set (Module.End ℝ V)) = range ρ)
    (cont : Continuous ρ) : ModelOperations.Reversible O :=
  ClosedControls.inverse_of_closed compact span (by rw [actual]; exact ClosedControls.of_compact cont)

end Theory.Axioms
