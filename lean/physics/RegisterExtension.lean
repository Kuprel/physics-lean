import math.RegisterAccess
import physics.Axioms

/-!
# The register laws with the full quantum pair group

Full pair access supplies unitary changes from two qubits upwards.
Appending idle bits rules out extra changes at all widths, including
one bit. This comparison uses the standard matrix tables and states.
-/
namespace Theory.RegisterExtension
noncomputable section
open Axioms QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample ModelOperations ManyTables LocalExperiments
open LocalTableActions

variable {O : QuantumTheory.Family quantumSystem}

/-- With identical bit charts, requesting exchange on product states is
enough. No identification of the joint state space is assumed. -/
theorem idle_iff_of_swap_request {F : ℕ → StateCount.System} {T : Tables F}
    {L : QuantumTheory.Family F} {b : Sites F} {D : PairFromModel.Changes}
    {J : PairWigner.Chart} (same : b 1 = b 0) (swap : RegisterExchange.RequestsSwap D J)
    (pair : IdlePlacement.PairAccess T L b D J) : IdleExtensions T L ↔ AppendIdle T L :=
  ⟨fun h => h.1,fun h => ⟨h,(RegisterExchange.ports_iff L same swap (pair 1 le_rfl)).mp (h 0)⟩⟩

theorem second_of_access (first : AppendIdle model.tables O)
    (pair : IdlePlacement.PairAccess model.tables O sites pairChanges standard) : LocalTableActions.RightIdle model.tables O :=
  (ports_iff (O := O) ((local_use_iff_pure exact_pair).mp (pair 1 le_rfl))).mp (first 0)

theorem first_iff (hs : StandardStates O) (pair : IdlePlacement.PairAccess model.tables O sites pairChanges standard) :
    AppendIdle model.tables O ↔ ∀ n, (O (size n)).changes ≤ (family (size n)).changes := by
  constructor
  · intro idle n
    exact idle_only_turns (hs n) (hs (n+1)) (idle n)
  · intro sub n g hg
    obtain ⟨f,hf,act⟩ := DeviceExample.idle n g (sub n hg)
    exact ⟨f,(access_iff hs).mp pair (n+1) (by omega) hf,act⟩

/-- For these states and charts, appending idle bits and pair access
jointly leave freedom only in the one-bit submonoid of unitary changes. -/
theorem register_laws_iff (hs : StandardStates O) :
    AppendIdle model.tables O ∧ IdlePlacement.PairAccess model.tables O sites pairChanges standard ↔
      (O 2).changes ≤ (family 2).changes ∧
      ∀ n, 1 ≤ n → (O (size n)).changes = (family (size n)).changes := by
  constructor
  · rintro ⟨first,pair⟩
    have sub := (first_iff hs pair).mp first
    exact ⟨sub 0,fun n hn => le_antisymm (sub n) ((access_iff hs).mp pair n hn)⟩
  · rintro ⟨bit,eq⟩
    have pair := (access_iff hs).mpr (fun n hn => (eq n hn).ge)
    have first : AppendIdle model.tables O := by
      apply (first_iff hs pair).mpr
      rintro (_|n)
      · exact bit
      · exact (eq (n+1) (by omega)).le
    exact ⟨first,pair⟩

/-- In particular, extending two bits to three can fail. -/
theorem pair_without_extension :
    IdlePlacement.PairAccess model.tables (extraAt 4) sites pairChanges standard ∧
    LocalTableActions.RightIdle model.tables (extraAt 4) ∧ ¬ AppendIdle model.tables (extraAt 4) := by
  obtain ⟨pair,second,step⟩ := one_missing_width 1 le_rfl
  exact ⟨pair,second,fun h => (step 1).mp (h 1) rfl⟩

/-- Full pair access alone need not supply either placement. -/
theorem pair_without_ports :
    IdlePlacement.PairAccess model.tables (extraAt 2) sites pairChanges standard ∧
    ¬ LocalTableActions.RightIdle model.tables (extraAt 2) ∧ ¬ AppendIdle model.tables (extraAt 2) := by
  have pair := extra_access 2
  have bad : ¬ LocalTableActions.RightIdle model.tables (extraAt 2) :=
    fun h => transpose_not_turn 2 ((second_iff (extra_states 2) pair).mp h (transpose_allowed 2))
  exact ⟨pair,bad,fun h => bad (second_of_access h pair)⟩

end
end Theory.RegisterExtension
