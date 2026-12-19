import math.IdleConverse
import physics.IdlePlacement
import physics.RegisterDescent
import physics.IdentityControls

/-!
# The idle placements on fixed matrix registers

Two idle positions and access to a full set of pair devices give
the same controls as appending together with routing for
the full pair group in standard coordinates. The bit controls can be
a proper submonoid. Even after both placements have been checked at
each width there is no supply of unimplemented two-bit devices.
-/
namespace Theory.RegisterExtension
noncomputable section
open Axioms QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample ModelOperations ManyTables LocalExperiments
open LocalTableActions IdlePlacement

variable {O : QuantumTheory.Family quantumSystem}

theorem slots_access_iff :
    (IdleSlots model.tables O ∧ PurePairUse model.tables sites 1 (O 4)) ↔
      (AppendIdle model.tables O ∧ PairAccess model.tables O sites pairChanges standard) := by
  have axes : Coherent sites := fun _ => rfl
  constructor
  · rintro ⟨idle,gates⟩
    exact ⟨idle.append _ _,idle.wider.pair_access axes (gates.local_use exact_pair.2)⟩
  · rintro ⟨append,pair⟩
    obtain ⟨base,wide⟩ := (routing_iff (O := O) (T := model.tables) axes exact_pair.1).mp
      ⟨pair,fun n _ => append n⟩
    refine ⟨idle_slots_iff.mpr ⟨?_,wide⟩,base.pure_pairs exact_pair.1⟩
    rintro (_|_)
    · exact append 0
    · exact (previous_iff _ _).mpr (second_of_access append pair)

/-- On the concrete quantum model no extra device is required. -/
theorem standard_slots : IdleSlots model.tables family :=
  (slots_access_iff.mpr ⟨DeviceExample.idle,fun n _ => DeviceExample.pair_use n⟩).1

theorem slots_iff (hs : StandardStates O) :
    (IdleSlots model.tables O ∧ PurePairUse model.tables sites 1 (O 4)) ↔
      (O 2).changes ≤ (family 2).changes ∧
      ∀ n, 1 ≤ n → (O (size n)).changes = (family (size n)).changes :=
  slots_access_iff.trans (register_laws_iff hs)

theorem exact_iff_pair (states : ControlDescent.DensityStates O)
    (sel : RegisterDescent.SelectedRestrictions O) :
    ControlDescent.Exact O ↔ IdleSlots model.tables O ∧ PurePairUse model.tables sites 1 (O 4) :=
  (RegisterDescent.exact_iff_registers states sel).trans slots_access_iff.symm

/-- When the two-bit devices cannot reach every partner at one
width, the append rule still reaches all but the very last partner. -/
theorem missing_previous (n : ℕ) (hn : 1 ≤ n) :
    let L := RegisterWidths.limitedAt n
    AppendIdle model.tables L ∧ RightIdle model.tables L ∧
      PurePairUse model.tables sites 1 (L 4) ∧ ¬ A14 model.tables L n .previous ∧
      ∀ j : Fin (n+2), ∀ hj : 0 ≠ j,
        LocalUseAt model.tables sites (n+1) pairChanges standard (L (size (n+1))) j hj ↔
          j ≠ Fin.last (n+1) := by
  intro L
  have first := RegisterWidths.first n
  have yes := RegisterWidths.missing n 1 le_rfl
  have keep := (RegisterWidths.missing n n hn).mpr (by omega)
  have fail := mt (RegisterWidths.missing n (n+1) (Nat.succ_pos n)).mp (not_not.mpr rfl)
  have last := only_last_missing (O := L) hn (first n) keep fail
  refine ⟨first,RegisterWidths.second n hn,
    (local_use_iff_pure exact_pair).mp (yes.mpr (by omega)),fun wrong => ?_,last⟩
  have pos (m : ℕ) (hm : 1 ≤ m) : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro h
    have eq := congrArg Fin.val h
    simp at eq
    omega
  apply (last _ (pos _ (Nat.succ_pos n))).mp _ rfl
  exact step_at (O := L) hn (fun _ => rfl) wrong (keep _ (pos n hn)) (order_mid n)

/-- Idle extensions alone do not turn an arbitrary request into a
two-bit device, even with all density matrices and bounded tests. -/
theorem identity_example :
    let L := IdentityControls.restrict family
    IdleSlots model.tables L ∧ ¬ PurePairUse model.tables sites 1 (L 4) := by
  intro L
  refine ⟨IdentityControls.slots _ _,fun h => ?_⟩
  have sub := turns_of_pure le_rfl (show (L 4).states = (family 4).states from rfl) h
  exact RegisterControls.limited_proper 0 (sub.trans (show ⊥ ≤ _ from bot_le))

end
end Theory.RegisterExtension
