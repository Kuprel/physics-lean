import math.ControlDescent
import physics.RegisterOmissions

/-!
# Register laws from sparse pair tests and the bit

At each adjacent pair of capacities use just one omitted outcome of
one complete quantum measurement. Its exact image and restriction
property suffice for downward propagation. These results assume the
standard state sets, product tables, site conventions and pair chart.
They do not assume a classification of the actual control groups.
-/
namespace Theory.RegisterDescent
noncomputable section
open Axioms QuantumOperations QuantumCone QuantumExample QuantumPairExample
open QuantumSystems ManyTables LocalExperiments RegisterExtension ControlDescent
open ModelOperations CompleteReadouts LocalTableActions

variable (O : QuantumTheory.Family quantumSystem)

/-- One complete readout and one exact image with restriction.
The chart may vary independently at every step. -/
def SelectedRestrictions : Prop :=
  ∀ k, 1 ≤ k → ∃ (Q : Complete (family (k+1)) (k+1)), ∃ j,
    A16 (O k) (O (k+1)) (Q.p 0) j ∧ A19 (O k) (O (k+1)) j

def SelectedExtensions : Prop :=
  ∀ k, 1 ≤ k → ∃ (Q : Complete (family (k+1)) (k+1)), ∃ j,
    A16 (O k) (O (k+1)) (Q.p 0) j ∧ A18 (O k) (O (k+1)) j

variable {O}

theorem restrictions (states : DensityStates O) (sel : SelectedRestrictions O) :
    Restrictions O := by
  intro k hk
  obtain ⟨Q,j,face,r⟩ := sel k hk
  unfold A16 at face
  rw [states _ hk,states _ (by omega)] at face
  exact ⟨j,MatrixInclusions.of_readout Q face,r⟩

theorem extensions (states : DensityStates O) (sel : SelectedExtensions O) :
    Extensions O := by
  intro k hk
  obtain ⟨Q,j,face,r⟩ := sel k hk
  unfold A16 at face
  rw [states _ hk,states _ (by omega)] at face
  exact ⟨j,MatrixInclusions.of_readout Q face,r⟩

theorem selected_of_subspaces (states : DensityStates O)
    (tests : ∀ n, 1 ≤ n → (family n).effects ⊆ (O n).effects)
    (subspaces : TestExtension.Subspaces O) : SelectedRestrictions O ∧ SelectedExtensions O := by
  have step (k : ℕ) (hk : 1 ≤ k) :=
    let Q := FaceControls.basisReadout (k+1)
    subspaces k hk Q.x Q.p (fun i => (states _ (Nat.succ_pos k)).symm.subset (Q.state i))
      (fun i => tests _ (Nat.succ_pos k) (Q.test i)) Q.exact_on
      (fun y hy => Q.total _ ((states _ (Nat.succ_pos k)).subset hy))
  constructor
  · intro k hk
    obtain ⟨j,h,_,_,r⟩ := step k hk
    exact ⟨FaceControls.basisReadout _,j,h.2,r⟩
  · intro k hk
    obtain ⟨j,h,_,e,_⟩ := step k hk
    exact ⟨FaceControls.basisReadout _,j,h.2,e⟩

/-- At positive capacities the full set of quantum pair requests is
equivalent to its pure-product version along an unbounded collection
of widths. No transformation extension is used. -/
theorem access_iff_cofinal (states : DensityStates O) (sel : SelectedRestrictions O) :
    IdlePlacement.PairAccess model.tables O sites pairChanges standard ↔ CofinalPairs O := by
  refine ⟨fun access k => ?_,fun pairs => ?_⟩
  · exact ⟨k+1,Nat.succ_pos k,(Nat.le_add_right k 2).trans (k+2).lt_two_pow_self.le,
      (local_use_iff_pure exact_pair).mp (access _ (Nat.succ_pos k))⟩
  · have all := (cofinal_iff states (restrictions states sel)).mp pairs
    exact (access_iff (registers states)).mpr fun _ _ => all _ (Nat.pow_pos (by decide))

theorem exact_iff (states : DensityStates O) (sel : SelectedRestrictions O) :
    Exact O ↔ First model.tables O ∧ CofinalPairs O := by
  have r := restrictions states sel
  constructor
  · intro h
    have pairs := (cofinal_iff states r).mpr (fun k hk => (h k hk).ge)
    exact ⟨(exact_iff_first states r pairs).mp h,pairs⟩
  · rintro ⟨first,pairs⟩
    exact (exact_iff_first states r pairs).mpr first

theorem exact_iff_registers (states : DensityStates O) (sel : SelectedRestrictions O) :
    Exact O ↔ AppendIdle model.tables O ∧ IdlePlacement.PairAccess model.tables O sites pairChanges standard := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact (register_laws_iff (registers states)).mpr
      ⟨(h 2 (by decide)).le,fun _ _ => h _ (Nat.pow_pos (by decide))⟩
  · exact (exact_iff states sel).mpr ⟨h.1 0,(access_iff_cofinal states sel).mp h.2⟩

/-- Appending at all widths, the other port and exact unitary controls
at every positive capacity are equivalent once the pair tests hold. -/
theorem first_iff_exact (states : DensityStates O) (sel : SelectedRestrictions O)
    (pairs : CofinalPairs O) : AppendIdle model.tables O ↔ Exact O :=
  ⟨fun h => (exact_iff states sel).mpr ⟨h 0,pairs⟩,
    fun h => ((exact_iff_registers states sel).mp h).1⟩

theorem second_iff_exact (states : DensityStates O) (sel : SelectedRestrictions O)
    (pairs : CofinalPairs O) : LocalTableActions.RightIdle model.tables O ↔ Exact O := by
  rw [second_iff (registers states) ((access_iff_cofinal states sel).mpr pairs)]
  have r := restrictions states sel
  exact (exact_iff_bit states r ((cofinal_iff states r).mp pairs)).symm

theorem ports_equivalent (states : DensityStates O) (sel : SelectedRestrictions O)
    (access : IdlePlacement.PairAccess model.tables O sites pairChanges standard) :
    AppendIdle model.tables O ↔ LocalTableActions.RightIdle model.tables O := by
  have pairs := (access_iff_cofinal states sel).mp access
  exact (first_iff_exact states sel pairs).trans (second_iff_exact states sel pairs).symm

/-- With both directions of omission the transpose convention is
uniform at all capacities. The witnesses for the two directions may
even use different omitted outcomes. -/
theorem two_families (states : DensityStates O) (down : SelectedRestrictions O)
    (up : SelectedExtensions O) (pairs : CofinalPairs O) : Exact O ∨ Maximal O := by
  have r := restrictions states down
  exact ControlDescent.uniform states r (extensions states up) ((cofinal_iff states r).mp pairs)

end
end Theory.RegisterDescent
