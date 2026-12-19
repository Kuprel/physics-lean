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

/-- Test A12 and A13 with the same real representation space, group
and two distinct endpoints. This concerns reachability of one pair,
without assuming transitivity on all extreme states. -/
theorem independent_control_laws :
    let fixed : ℝˣ →* (ℝ →L[ℝ] ℝ) := 1
    (ClosedControls fixed ∧ ¬ A13 fixed 1 2) ∧
    (¬ ClosedControls scales ∧ A13 scales 1 2) := by
  intro fixed
  refine ⟨⟨?_,?_⟩,nonclosed_controls,scales_joined (by norm_num)⟩
  · have images : range fixed = {1} := by
      ext f
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨1,(show f = 1 from h).symm⟩⟩
    exact show IsClosed (range fixed) by rw [images]; exact isClosed_singleton
  · rintro ⟨⟨_,g,rfl⟩,_,eq⟩
    exact (by norm_num : (1:ℝ) ≠ 2) eq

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
