import math.PairImplementation
import physics.Axioms

/-!
# Routing an implemented pair control

Only the two selected placements of an additional idle bit are used.
The base operation must exist on the original pair. The final theorem
obtains that fact from the group of actual pair devices.
-/
namespace Theory.Axioms
noncomputable section
open StateCount ManyTables QuantumTheory IdlePlacement PairWigner PairGates
open LocalExperiments PairTables ThreeDimensions

variable {F : ℕ → StateCount.System} {T : Tables F} {O : Family F}
  {b : Sites F} {D : PairFromModel.Changes} {J : Chart}

/-- Only extensions starting at widths of at least two bits. -/
def WiderIdle (T : Tables F) (O : Family F) : Prop := ∀ n, 1 ≤ n → ∀ p, A14 T O n p

theorem IdleSlots.wider (slots : IdleSlots T O) : WiderIdle T O :=
  fun n _ => slots n

theorem idle_slots_iff : IdleSlots T O ↔ IdlePair T O ∧ WiderIdle T O := by
  refine ⟨fun h => ⟨h 0,h.wider⟩,?_⟩
  rintro ⟨small,wide⟩ (_|n)
  · exact small
  · exact wide _ (Nat.succ_pos n)

/-- To connect site zero to one chosen partner, test one position
per added bit. Later insertions need no common calibration. -/
theorem route_to {n : ℕ} (hn : 1 ≤ n) (j : Fin (n+1)) (hj : 0 ≠ j)
    (axes : ∀ m, 1 ≤ m → m < j.val → b (m+1) = b m)
    (idle : ∀ m, 1 ≤ m → m < n → A14 T O m (insertion m j.val))
    (base : LocalUse T b 1 D J (O 4)) : LocalUseAt T b n D J (O (size n)) j hj :=
  lift_to hn j hj axes idle base

theorem WiderIdle.pair_access (idle : WiderIdle T O) (axes : Coherent b)
    (base : LocalUse T b 1 D J (O 4)) : PairAccess T O b D J :=
  lift_pair axes idle base

theorem WiderIdle.implemented {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group H] {S : Set V}
    (idle : WiderIdle T O) (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
    (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (ho : Orientation J)
    (A : PairAction C (lastTable T 0) H)
    (physical : ∀ g, (A.act g).toLinearMap ∈ (O 4).changes) :
    PairAccess T O (SiteAxes.sites C hi K J) (pairGroup C (lastTable T 0) K hi A) J :=
  idle.pair_access (PairCoordinates.coherent C hi K J)
    (PairCoordinates.base C hi K J T A ho physical)

end
end Theory.Axioms
