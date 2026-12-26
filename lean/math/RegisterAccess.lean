import math.ControlDescent
import math.RegisterExchange
import math.IdlePlacement

/-!
# Pair access on density matrices

Allow arbitrary sets of laboratory controls. Compare access with the
full unitary group, derive the other port by exchange, and test how
one extra symmetry at a single width affects spectator extension.
-/
namespace Theory.RegisterExtension
noncomputable section
open QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample ModelOperations ManyTables LocalExperiments
open LocalTableActions

variable {O : QuantumTheory.Family quantumSystem}

/-- No assumption on tests or on systems of non-binary capacity. -/
def StandardStates (O : QuantumTheory.Family quantumSystem) : Prop :=
  ∀ n, (O (size n)).states = (family (size n)).states

theorem access_iff (hs : StandardStates O) :
    IdlePlacement.PairAccess model.tables O sites pairChanges standard ↔
      ∀ n, 1 ≤ n → (family (size n)).changes ≤ (O (size n)).changes :=
  forall_congr' fun n => forall_congr' fun hn => full_pair_iff hn (hs n)

/-- If the requested actions are exactly the unitaries in one pair
chart, restricting the probes to pure products is lossless. -/
theorem access_iff_pure {F : ℕ → StateCount.System} {T : Tables F}
    {L : QuantumTheory.Family F} {b : Sites F} {D : PairFromModel.Changes}
    {J : PairWigner.Chart} (exactPair : PairGroup.Exact D J) :
    IdlePlacement.PairAccess T L b D J ↔ ∀ n, 1 ≤ n → PurePairUse T b n (L (size n)) :=
  forall_congr' fun _ => forall_congr' fun _ => local_use_iff_pure exactPair

/-- In the standard charts even the pure-product test from the
register reconstruction at width two suffices. -/
theorem ports_iff (pair : PurePairUse model.tables sites 1 (O 4)) :
    First model.tables O ↔ LocalTableActions.RightIdle model.tables O :=
  RegisterExchange.ports_iff O rfl
    (RegisterExchange.of_flip (exact_pair.1 _ StarGates.flip_unitary))
    (pair.local_use exact_pair.2)

theorem second_iff (hs : StandardStates O) (pair : IdlePlacement.PairAccess model.tables O sites pairChanges standard) :
    LocalTableActions.RightIdle model.tables O ↔ (O 2).changes ≤ (family 2).changes := by
  have all : (family 4).changes ≤ (O 4).changes := (access_iff hs).mp pair 1 le_rfl
  constructor
  · intro right
    exact idle_only_turns (hs 0) (hs 1) ((ports_iff (O := O)
      ((local_use_iff_pure exact_pair).mp (pair 1 le_rfl))).mpr right)
  · intro sub g hg
    obtain ⟨f,hf,act⟩ := DeviceExample.right_idle g (sub hg)
    exact ⟨f,all hf,act⟩

/-- Permit all reversible density-preserving linear changes at just
one capacity, leaving every other system unchanged. -/
def extraAt (k : ℕ) : QuantumTheory.Family quantumSystem :=
  fun n => if n = k then unrestricted n else family n

theorem extra_states (k : ℕ) : StandardStates (extraAt k) := by
  intro n
  unfold extraAt
  split <;> rfl

theorem extra_access (k : ℕ) : IdlePlacement.PairAccess model.tables (extraAt k) sites pairChanges standard := by
  apply (access_iff (extra_states k)).mpr
  intro n _ g hg
  unfold extraAt
  split
  · exact (family _).onto g hg
  · exact hg

/-- Even with the other port and full pair access, any step of appending
starting with at least two bits can be the unique failing step.
Here n indexes the transition from n+1 bits to n+2 bits. -/
theorem one_missing_width (n : ℕ) (hn : 1 ≤ n) :
    let L := extraAt (size n)
    IdlePlacement.PairAccess model.tables L sites pairChanges standard ∧ LocalTableActions.RightIdle model.tables L ∧
      ∀ m, Spectator.Idle model.tables m (L (size m)) (L (size (m+1))) ↔ m ≠ n := by
  have hs := extra_states (size n)
  have pair := extra_access (size n)
  have same (m : ℕ) (h : m ≠ n) : extraAt (size n) (size m) = family (size m) :=
    ite_eq_right (fun e => h (size_inj e))
  refine ⟨pair,(second_iff hs pair).mpr ?_,fun m => ?_⟩
  · change (extraAt (size n) (size 0)).changes ≤ (family (size 0)).changes
    rw [same 0 (by omega)]
  constructor
  · intro idle e
    subst m
    have sub := idle_only_turns (hs n) (hs (n+1)) idle
    have two : 1 < size n := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n+1))
    let _ : Nontrivial (Fin (size n)) := Fin.nontrivial_iff_two_le.mpr two
    unfold extraAt at sub
    rw [ite_eq_left rfl] at sub
    exact transpose_not_turn _ (sub (transpose_allowed _))
  · intro h g hg
    rw [same m h] at hg
    obtain ⟨f,hf,act⟩ := DeviceExample.idle m g hg
    exact ⟨f,(access_iff hs).mp pair _ (by omega : 1 ≤ m+1) hf,act⟩

end
end Theory.RegisterExtension

namespace Theory.RegisterDescent
open ControlDescent RegisterExtension QuantumCone
variable {O : QuantumTheory.Family quantumSystem}

theorem registers (states : DensityStates O) : StandardStates O :=
  fun _ => states _ (Nat.pow_pos (by decide))

end Theory.RegisterDescent
