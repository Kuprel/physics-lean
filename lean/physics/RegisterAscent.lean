import math.ControlAscent
import physics.SlotExamples
import physics.NestedOmissions

/-!
# Routing from bit motion and extension on matrix state spaces

With the density matrices fixed, A13 on the bit and A18 on standard
charts for two coordinate faces at each step give every unitary. In
particular they give pair access without either idle placement.
Allowing the append rule on the bit gives the other port.
On an unbounded set of registers the append rule also rules out every
extra transformation. No pair transport or A19 is needed for this route.
-/
namespace Theory.RegisterAscent
noncomputable section
open Matrix Axioms QuantumOperations QuantumCone QuantumSystems QuantumExample
open QuantumPairExample ControlDescent RegisterExtension RegisterTransport
open MatrixInclusions FaceGeneration ControlAscent RegisterDescent CompleteReadouts
open ManyTables ModelOperations LocalTableActions IdlePlacement LocalExperiments
open FaceControls (basisReadout)

variable {O : QuantumTheory.Family quantumSystem}

/-- Two different omitted coordinates at each step, starting with
two levels to three. The charts use only matrix geometry. -/
def StandardLifts (O : QuantumTheory.Family quantumSystem) : Prop :=
  ∀ k, 2 ≤ k → ∃ i j : Fin (k+1), i ≠ j ∧ ∀ l, l = i ∨ l = j →
    A18 (O k) (O (k+1)) (ControlAscent.chart l)

/-- The two charts can also be supplied with the exact-image law. -/
def ReadoutLifts (O : QuantumTheory.Family quantumSystem) : Prop :=
  ∀ k, 2 ≤ k → ∃ i j : Fin (k+1), i ≠ j ∧ ∀ l, l = i ∨ l = j → ∃ f,
    A16 (O k) (O (k+1)) ((basisReadout (k+1)).p l) f ∧ A18 (O k) (O (k+1)) f

theorem ReadoutLifts.faces (up : ReadoutLifts O) (states : DensityStates O) : Faces O := by
  intro k hk
  obtain ⟨i,j,ne,charts⟩ := up k hk
  refine ⟨i,j,ne,fun l h => ?_⟩
  obtain ⟨f,im,ext⟩ := charts l h
  unfold A16 at im
  rw [states k (by omega),states _ (by omega),← face_eq] at im
  exact ⟨f,im,ext⟩

theorem of_subspaces (states : DensityStates O)
    (tests : ∀ n, 3 ≤ n → (family n).effects ⊆ (O n).effects)
    (sub : TestExtension.Subspaces O) : ReadoutLifts O := by
  intro k hk
  obtain ⟨i,j,ne⟩ := two_indices hk
  refine ⟨i,j,ne,fun l _ => ?_⟩
  let Q := basisReadout (k+1)
  let σ := Equiv.swap 0 l
  have eq := states (k+1) (by omega)
  obtain ⟨f,h,_,ext,_⟩ := sub k (by omega) (Q.x ∘ σ) (Q.p ∘ σ)
    (fun m => eq.symm.subset (Q.state (σ m))) (fun m => tests _ (by omega) (Q.test (σ m)))
    (fun m n => by simp only [Function.comp_apply,Q.exact_on,Equiv.apply_eq_iff_eq])
    (fun y hy => (Equiv.sum_comp σ (fun m => Q.p m y)).trans (Q.total y (eq.subset hy)))
  exact ⟨f,by simpa [σ,Q] using h.2,ext⟩

theorem bit_motion (states : DensityStates O) (bit : Transport (O 2)) :
    ControlOrientation.Motion (O 2) := by
  obtain ⟨_,_,ρ,actual,move⟩ := bit
  exact ControlOrientation.motion (states _ (by decide)) actual move

/-- Continuous motion on one bit and extensions on two coordinate
faces per dimension supply all finite unitary conjugations. -/
theorem unitary_controls (states : DensityStates O) (bit : Transport (O 2))
    (up : StandardLifts O) : AllTurns O :=
  ControlAscent.turns states (bit_motion states bit) (faces_of_standard up)

local notation "Access" => PairAccess model.tables O sites pairChanges standard

/-- Pair access from bit motion and extension onto faces. -/
theorem access (states : DensityStates O) (bit : Transport (O 2)) (up : StandardLifts O) :
    Access :=
  (access_iff (registers states)).mpr fun _ _ =>
    unitary_controls states bit up _ (Nat.pow_pos (by decide))

theorem access_of_readout (states : DensityStates O) (bit : Transport (O 2))
    (up : ReadoutLifts O) : Access :=
  (access_iff (registers states)).mpr fun _ _ =>
    ControlAscent.turns states (bit_motion states bit) (up.faces states) _ (Nat.pow_pos (by decide))

/-- The bit instance with a final idle position suffices for the second port. -/
theorem second (states : DensityStates O) (bit : Transport (O 2)) (up : StandardLifts O)
    (first : A14 model.tables O 0 .last) : RightIdle model.tables O :=
  (ports_iff (O := O) ((local_use_iff_pure exact_pair).mp (access states bit up 1 le_rfl))).mp first

theorem of_exact (states : DensityStates O) (exact : Exact O) : StandardLifts O := by
  intro k hk
  obtain ⟨i,j,ne⟩ := two_indices hk
  refine ⟨i,j,ne,fun l _ g hg => ?_⟩
  rw [exact _ (by omega)] at hg
  obtain ⟨f,hf,h⟩ := (chart_spec l).1.extend (Nat.le_succ k) _ hg
  rw [← states k (by omega)] at h
  exact ⟨f,(exact _ (by omega)).ge hf,h⟩

theorem cofinal (first : AppendIdle model.tables O) : CofinalIdle O := by
  intro k
  exact ⟨k,(Nat.le_succ k).trans (k+1).lt_two_pow_self.le,first k⟩

theorem registers_of_exact (states : DensityStates O) (exact : Exact O) :
    AppendIdle model.tables O ∧ Access :=
  (register_laws_iff (registers states)).mpr
    ⟨(exact 2 (by decide)).le,fun _ _ => exact _ (Nat.pow_pos (by decide))⟩

theorem exact_iff_cofinal (states : DensityStates O) :
    Exact O ↔ Transport (O 2) ∧ StandardLifts O ∧ CofinalIdle O := by
  refine ⟨fun h => ⟨of_full (h 2 (by decide)),of_exact states h,
    cofinal (registers_of_exact states h).1⟩,?_⟩
  rintro ⟨bit,up,idle⟩
  exact exact_of_cofinal states (bit_motion states bit) (faces_of_standard up) idle

/-- Exact recovery with the append rule. The only registered
inputs here are A13 at capacity two, A14 at the final position and
A18 on the indicated charts. -/
theorem exact_iff_append (states : DensityStates O) :
    Exact O ↔ Transport (O 2) ∧ StandardLifts O ∧ AppendIdle model.tables O := by
  refine ⟨fun h => ⟨of_full (h 2 (by decide)),of_exact states h,
    (registers_of_exact states h).1⟩,?_⟩
  rintro ⟨bit,up,idle⟩
  exact (exact_iff_cofinal states).mpr ⟨bit,up,cofinal idle⟩

theorem slots (states : DensityStates O) (bit : Transport (O 2))
    (up : StandardLifts O) (idle : AppendIdle model.tables O) : IdleSlots model.tables O :=
  (slots_access_iff.mpr ⟨idle,access states bit up⟩).1

theorem restrictions (states : DensityStates O) (bit : Transport (O 2))
    (up : StandardLifts O) (idle : AppendIdle model.tables O) : A19.finite O :=
  NestedOmissions.finite_of_exact states ((exact_iff_append states).mpr ⟨bit,up,idle⟩)

/-- With one selected restriction at each step only the very first
spectator test is needed. -/
theorem exact_of_first (states : DensityStates O) (bit : Transport (O 2))
    (up : StandardLifts O) (down : SelectedRestrictions O)
    (first : A14 model.tables O 0 .last) : Exact O :=
  (RegisterDescent.exact_iff states down).mpr
    ⟨first,(access_iff_cofinal states down).mp (access states bit up)⟩

theorem readout_route (states : DensityStates O) (bit : Transport (O 2))
    (up : ReadoutLifts O) (idle : AppendIdle model.tables O) :
    Exact O ∧ Access ∧ IdleSlots model.tables O ∧ A19.finite O := by
  have h := exact_of_cofinal states (bit_motion states bit) (up.faces states) (cofinal idle)
  have a := access_of_readout states bit up
  exact ⟨h,a,(slots_access_iff.mpr ⟨idle,a⟩).1,NestedOmissions.finite_of_exact states h⟩

end
end Theory.RegisterAscent
