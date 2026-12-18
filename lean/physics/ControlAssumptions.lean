import math.ControlOrbits
import physics.ObservableControls

namespace Theory.ControlAssumptions
open Set OperationalProperties Axioms

variable {V G I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V)) {S : Set V}

/-- The path condition is recovered exactly by using actual orbit labels. -/
theorem common_iff : PureTransport ρ S ↔
    Single S (controlOrbit ρ) ∧ Sectorwise ρ S (controlOrbit ρ) :=
  ⟨fun h => ⟨h.single,h.sectorwise _⟩, fun ⟨one,move⟩ x hx y hy =>
    move x hx y hy (one x hx y hy)⟩

theorem invariant_label (h : PureTransport ρ S)
    (label : V → I) (invariant : ∀ g x, label (ρ g x) = label x) :
    Single S label :=
  single_of_invariant ρ h.endpoint label invariant
end Theory.ControlAssumptions
