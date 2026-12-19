import math.IdleConverse
import physics.IdlePlacement
import physics.SourceReconstruction

/-!
# Two descriptions of register controls

For an actual apparatus the two-bit group acts by construction. With
pair transport, at least one compatible chart gives all pair unitaries.
Consequently the two idle placements at larger widths ask exactly as
much as appending an idle bit together with pair access.
No prior identification of the large state spaces is used.
-/
namespace Theory.Reconstruction.Apparatus
noncomputable section
open StateCount Laboratory ManyTables Axioms IdlePlacement ThreeDimensions
open QubitFromModel PairFromModel PairGates TwoBits
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H] (s : Apparatus F G H)

local notation "T₀" => Laboratory.tables s.m.L
local notation "O₀" => observed s.m.D

/-- Quantify over all compatible coordinate choices in the
reconstruction. This proposition is only used for comparison. -/
def Routed : Prop :=
  ∀ K, Coordinates s.model K → ∀ J, Orientation J → ⇑J '' s.model.states K = qubitPairs →
    PairAccess T₀ O₀ (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
      (s.model.changes K) J

theorem routed (idle : WiderIdle T₀ O₀) : s.Routed := by
  intro K _ J ho _
  exact idle.implemented s.m.reduction.chart s.m.reduction.shape.2 K ho s.action
    (fun g => (s.physical _).mpr ⟨g,fun _ => rfl⟩)

theorem slots_iff
    (motion : ∀ K, Coordinates s.model K → PairOperators.FromPole (s.model.states K)
      (s.model.changes K)) :
    IdleSlots T₀ O₀ ↔ IdleExtensions T₀ O₀ ∧ s.Routed := by
  constructor
  · exact fun h => ⟨h.extensions _ _,s.routed h.wider⟩
  rintro ⟨idle,pair⟩
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  obtain ⟨k,K,hk⟩ := model_meets_pair_hypotheses s.model
  have dim : k = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst k
  obtain ⟨J,ho,hj,hd⟩ := OperationalRegisters.universal_chart s.model hk (s.extend K hk)
    (PairOperators.paths s.model hk (motion K hk))
  have axes := PairCoordinates.coherent s.m.reduction.chart s.m.reduction.shape.2 K J
  exact idle_slots_iff.mpr ⟨s.idle,((routing_iff (T := T₀) (O := O₀) axes hd).mp
    ⟨pair K hk J ho hj,fun n _ => idle.1 n⟩).2⟩

end
end Theory.Reconstruction.Apparatus
