import physics.Axioms
import physics.ExperimentalConditions
import math.IdentityObservations
import math.ReconstructionObstruction
import physics.IdentityControls
import physics.JointOutcomes
import physics.Reconstruction
import physics.DeviceExample
import math.MatrixObservations

open Theory.OperationalProperties Theory.StaticExperiments

namespace Theory.ReconstructionObstruction
noncomputable section
open Set Matrix StateCount Reconstruction Laboratory Axioms ExperimentalConditions ManyTables
open QuantumCone QuantumOperations MatrixLabs IdentityControls LaboratoryPairs
open scoped ComplexOrder Kronecker NNReal

theorem grouped {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : JointOutcomes.Recorded devices ha hb := by
  apply JointOutcomes.of_full devices (units ha hb)
  change ∀ g : Module.Dual ℝ (quantumSystem (a*b)).Space,
    MapsTo g (O (a*b)).states (Icc (0:ℝ) 1) → g ∈ (O (a*b)).effects
  rw [same]
  exact fun _ h => h

/-- All positive ordered pairs, including pairs with either order of
conditioning. The four recorded cells are built from these same tests. -/
theorem pairs {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let E := experiment devices (units ha hb)
    A9 E ∧ ConditionalStates E ∧ ConditionalStates (WeightedTables.swap E) ∧ A11 E ∧
      JointOutcomes.Recorded devices ha hb :=
  ⟨LaboratoryPairs.independent _ _,condition _ _,reverse_condition _ _,
    LaboratoryPairs.tomography _ _,grouped ha hb⟩

theorem bit_coordinates {a : ℕ} (ha : 1 ≤ a) :
    ∃ (n : ℕ) (p : Fin n → (O 2).effects),
      BitCoordinates (experiment devices (units ha (by decide))) p ∧
      A6 (experiment devices (units ha (by decide))) p :=
  reference devices _ (TestCones.closed_of_complete (MatrixLabs.complete _)) bit_nontrivial

/-- The same family throughout. The identity controls satisfy ClosedControls
and the former sectorwise rule in any real normed coordinates. -/
def formerOperational : Prop :=
    (∀ n, A1 (O n) ∧ ModelOperations.Sequential ((O n).changes : Set (Module.End ℝ (quantumSystem n).Space)) ∧
      A2 (O n)) ∧
    (∀ a b (ha : 1 ≤ a) (hb : 1 ≤ b),
      let E := experiment devices (units ha hb)
      A9 E ∧ ConditionalStates E ∧ ConditionalStates (WeightedTables.swap E) ∧ JointOutcomes.Recorded devices ha hb ∧ A11 E) ∧
    (∀ n (e : Fin n ≃ Fin n), A3 (O n) (QuantumOperations.chart e)) ∧
    (∀ a (ha : 1 ≤ a), ∃ (n : ℕ) (p : Fin n → (O 2).effects),
      BitCoordinates (experiment devices (units ha (by decide))) p ∧
      A6 (experiment devices (units ha (by decide))) p) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V),
      ClosedControls (1 : Unit →* (V →L[ℝ] V)) ∧ Sectorwise (1 : Unit →* (V →L[ℝ] V)) S id) ∧
    BitCompleteness (O 2) ∧ IdleExtensions (Laboratory.tables labs) O ∧
    (∀ b J, IdlePlacement.PairAccess (Laboratory.tables labs) O b ⊥ J) ∧
    TestExtension.Subspaces O

theorem laboratories : formerOperational := by
  refine ⟨?_,?_,?_,fun _ ha => bit_coordinates ha,?_,?_,?_,?_,?_⟩
  · rw [same]
    exact fun n => ⟨mixture n,sequential family n⟩
  · intro a b ha hb
    obtain ⟨h4,h5,rev,h9,h6⟩ := pairs ha hb
    exact ⟨h4,h5,rev,h6,h9⟩
  · rw [same]
    exact fun _ e => IdentityControls.record e
  · intro V _ _ S
    exact sectors S
  · rw [same]
    exact bit_tests
  · rw [same]
    exact IdentityControls.idle family _
  · rw [same]
    exact IdentityControls.access family _
  · rw [same]
    exact IdentityControls.faces

/-- Compare the actual test probabilities in two frames. The links at
every distance have speed one and the trivial time evolution has zero
generator. The predicates impose no relation between the static signal
and the available bit controls. -/
def physical : Prop :=
    (∀ n, A20 (fun (_ : Bool) (x : (O n).states) (e : (O n).effects) => e.val x.val)) ∧
    A21 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) ∧
    A22 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) (fun _ d => d) ∧
    A24 (fun _ : Unit => {0}) ∧
    E1 neutral ∧ E2 neutral ∧ E3 neutral ∧ E4 neutral

theorem observations : physical := by
  refine ⟨fun _ _ _ _ _ => rfl,fun _ d => d.val_nonneg,⟨1,one_pos,by simp⟩,
    fun _ => bddBelow_singleton,?_,?_,⟨1,by decide,1,one_pos,1,one_pos,?_⟩,
    ⟨1 / 2,by norm_num,?_⟩⟩
  · intro r hr
    exact inv_nonneg.mpr ((by simp [clearance,neutral] : 0 ≤ clearance neutral).trans hr.le)
  · exact tendsto_inv_atTop_zero
  · intro r hr
    have pos : 0 < r := one_pos.trans hr
    change 1 ≤ r ^ 1 * |r⁻¹|
    rw [pow_one,abs_of_pos (inv_pos.mpr pos),mul_inv_cancel₀ pos.ne']
  · intro s r _ _
    change 1 / 2 * (r⁻¹)^2 ≤ r⁻¹ * (r⁻¹ / 2)
    exact le_of_eq (by ring)

/-- With the former PureTransport the other premises permit this laboratory.
The stronger PureTransport excludes it for every choice of label by
`IdentityControls.excluded`. -/
theorem sectorwise_counterexample :
    formerOperational ∧ physical ∧ ¬ QuantumTheory.Reconstructed O 2 := by
  refine ⟨laboratories,observations,?_⟩
  rw [same]
  exact failure family
end
end Theory.ReconstructionObstruction
