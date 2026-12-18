import math.SectorContinuity
import physics.BitSectors
import physics.SectorReadings

namespace Theory.SectorContinuity
noncomputable section
open Set Axioms Symmetries StateFromTests SectorReadings

variable {I : Type*} [TopologicalSpace I]

/-- Continuity is equivalent to constancy on every preparation, even the
mixed ones. This uses the measured A1 coordinates directly. -/
theorem mixtures [TotallyDisconnectedSpace I] {A B J T U : Type*}
    (E : Experiment A B J T U) {n : ℕ} (tests : Fin n → U)
    (label : (Fin n → ℝ) → I) (a1 : A1 (BitGeometry.tables E)) :
    ContinuousOn label (range (coords E tests)) ↔
      ∀ x y, label (coords E tests x) = label (coords E tests y) := by
  rw [constant_iff (BitGeometry.convex E tests a1).isPreconnected]
  exact ⟨fun h x y => h _ (mem_range_self x) _ (mem_range_self y),
    by rintro h _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact h x y⟩

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}

variable [Group G] (ρ : G →* (V →L[ℝ] V))

/-- All intermediate preparations on a transport path are pure. -/
theorem connected_of_transport (mix : Convex ℝ S) (stable : ∀ g, ρ g '' S = S)
    (move : PureTransport ρ S) : IsPreconnected (S.extremePoints ℝ) :=
  isPreconnected_of_forall_pair fun x hx y hy =>
    orbit ρ mix stable hx hy (fun _ => ()) (move.sectorwise _) rfl

/-- Invariant labels are constant on the pure boundary, hence continuous there. -/
theorem continuous_of_invariant (label : V → I) (move : PureTransport ρ S)
    (invariant : ∀ g x, label (ρ g x) = label x) :
    ContinuousOn label (S.extremePoints ℝ) := by
  rcases (S.extremePoints ℝ).eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simp [h]
  · exact continuousOn_const.congr (fun x hx =>
      ControlAssumptions.single_of_invariant ρ move.endpoint label invariant x hx y hy)
end
end Theory.SectorContinuity
