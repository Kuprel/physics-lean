import physics.RegisterExtension
import physics.RegisterConditions

/-!
# A single missing width in the pair-access condition

The full unitary group is requested at every width. Protect one input
only at the selected width. Appending and second-port use remain possible.
-/
namespace Theory.RegisterWidths
noncomputable section
open Axioms QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample RegisterControls RegisterExtension ManyTables LocalExperiments

theorem first (n : ℕ) : AppendIdle model.tables (limitedAt n) := by
  intro m g hg
  have h := (sub n _).2.2 hg
  by_cases e : m = n
  · subst m
    rw [here]
    exact into_limited n g h
  · have ne : size (m+1) ≠ size (n+1) := fun a => e (Nat.succ.inj (size_inj a))
    rw [elsewhere n ne]
    exact DeviceExample.idle m g h

/-- For each width w+1 with at least two bits, keep the standard
quantum states and tests everywhere. Both idle laws and every other
width of full pair access hold. -/
theorem one_missing_pair_width (w : ℕ) (hw : 1 ≤ w) :
    ∃ L : QuantumTheory.Family quantumSystem,
      (∀ k, (L k).states = (family k).states ∧ (L k).effects = (family k).effects ∧
        (L k).changes ≤ (family k).changes) ∧ IdleExtensions model.tables L ∧
      ∀ m, 1 ≤ m → (LocalUse model.tables sites m pairChanges standard (L (size m)) ↔ m ≠ w) := by
  by_cases one : w = 1
  · subst w
    let S : Set RegisterLaw := {.pair}
    let L := lab S RegisterLaw.left RegisterLaw.right
    have firstPort : AppendIdle model.tables L := (RegisterLaw.pattern S .first).mpr (by simp [S])
    have secondPort : LocalTableActions.RightIdle model.tables L := (RegisterLaw.pattern S .second).mpr (by simp [S])
    refine ⟨L,unchanged S _ _,⟨firstPort,secondPort⟩,fun m hm => ?_⟩
    have away (h : m ≠ 1) : LocalUse model.tables sites m pairChanges standard (L (size m)) := by
      have big : 4 < size m := lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m+1))
      unfold L
      rw [large S _ _ big]
      exact DeviceExample.pair_use m
    refine ⟨fun use eq => ?_,away⟩
    subst m
    obtain ⟨R,hr,moved⟩ := request_moves
    have fix := (pair_iff S RegisterLaw.left_mem RegisterLaw.right_mem
      le_rfl (DeviceExample.pair_use 1)).mp use
    exact moved (fix R hr.1 .pair (by simp [S]))
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    exact ⟨limitedAt n,sub n,⟨first n,second n (by omega)⟩,missing n⟩

end
end Theory.RegisterWidths
