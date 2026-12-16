import FromAxioms.IdentityControls
import FromAxioms.JointOutcomes
import FromAxioms.MatrixLabs

/-!
# Why continuous reversibility must cover all pure states

Use the usual density matrices, all effects and the ordinary tensor
table for every system. Give the controls only the identity at each
size and fix the label to be the state coordinate. This is a choice of
data permitted by the earlier sectorwise version of A11. In particular the omissions
range over *all* complete distinguishing readouts, and the experiments
use the very preparations and tests on which reconstruction fails.
-/
namespace FromAxioms.ReconstructionObstruction
noncomputable section
open Set Matrix StateCount Reconstruction Laboratory SourceNode ManyTables
open QuantumCone QuantumOperations MatrixLabs IdentityControls LaboratoryPairs
open scoped ComplexOrder Kronecker NNReal

def devices : Dynamics labs where
  changes _ := ⊥
  onto := by
    intro n g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact image_id _

abbrev O := observed devices

theorem same : O = IdentityControls.lab := by
  unfold IdentityControls.lab
  rw [← MatrixLabs.same_family]
  rfl

theorem certain (n : ℕ) : (labs.tests n).total ∈ (labs.tests n).tests := by
  change read 1 ∈ (family n).effects
  intro x hx
  rw [MatrixLabs.total,show x.val.trace = 1 from hx.2,Complex.one_re]
  exact ⟨zero_le_one,le_rfl⟩

theorem units {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Units labs ha hb := by
  refine ⟨certain a,certain b,?_⟩
  intro z
  change read 1 (Products.slice ((kronEquiv a b).symm z) (read 1)) = read 1 z
  rw [tensor_read Matrix.isHermitian_one Matrix.isHermitian_one,LinearEquiv.apply_symm_apply]
  rw [kr,one_kronecker_one,submatrix_one_equiv]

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
    A4 E ∧ A5 E ∧ A5 (WeightedTables.swap E) ∧ A9 E ∧
      JointOutcomes.Recorded devices ha hb :=
  ⟨LaboratoryPairs.independent _ _,condition _ _,reverse_condition _ _,
    LaboratoryPairs.tomography _ _,grouped ha hb⟩

theorem bit_coordinates {a : ℕ} (ha : 1 ≤ a) :
    ∃ (n : ℕ) (p : Fin n → (O 2).effects),
      A7 (experiment devices (units ha (by decide))) p ∧
      A8 (experiment devices (units ha (by decide))) p :=
  reference devices _ (TestCones.closed_of_complete (MatrixLabs.complete _))

/-- The same family throughout. The identity controls satisfy A10
and the former sectorwise rule in any real normed coordinates. -/
def formerOperational : Prop :=
    (∀ n, A1 (O n) ∧ A2 ((O n).changes : Set (Module.End ℝ (quantumSystem n).Space)) ∧
      A3 (O n)) ∧
    (∀ a b (ha : 1 ≤ a) (hb : 1 ≤ b),
      let E := experiment devices (units ha hb)
      A4 E ∧ A5 E ∧ A5 (WeightedTables.swap E) ∧ JointOutcomes.Recorded devices ha hb ∧ A9 E) ∧
    (∀ n (e : Fin n ≃ Fin n), A6 (O n) (QuantumOperations.chart e)) ∧
    (∀ a (ha : 1 ≤ a), ∃ (n : ℕ) (p : Fin n → (O 2).effects),
      A7 (experiment devices (units ha (by decide))) p ∧
      A8 (experiment devices (units ha (by decide))) p) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V),
      A10 (1 : Unit →* (V →L[ℝ] V)) ∧ Sectorwise (1 : Unit →* (V →L[ℝ] V)) S id) ∧
    A12 (O 2) ∧ A13 (Laboratory.tables labs) O ∧
    (∀ b J, A14 (Laboratory.tables labs) O b ⊥ J) ∧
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

/-- The fixed neutral pair has unit radii. Every screen halves the
positive signal. A25 allows the inverse first power. -/
def neutral : StaticTest Unit Unit where
  pair := ()
  sourceCharge _ := 0
  probeCharge _ := 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius _ := 1
  probeRadius _ := 1
  bare _ r := r⁻¹
  screened _ _ r := r⁻¹ / 2
  admissible _ _ _ := True

/-- Compare the actual test probabilities in two frames. The links at
every distance have speed one and the trivial time evolution has zero
generator. The predicates impose no relation between the static signal
and the available bit controls. -/
def physical : Prop :=
    (∀ n, A19 (fun (_ : Bool) (x : (O n).states) (e : (O n).effects) => e.val x.val)) ∧
    A20 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) ∧
    A21 (fun (_ : Bool) (d : ℝ≥0) => (d : ℝ)) (fun _ d => d) ∧
    A22 (fun _ : Unit => {0}) ∧
    A23 neutral ∧ A24 neutral ∧ A25 neutral ∧ A26 neutral

theorem observations : physical := by
  refine ⟨fun _ _ _ _ _ => rfl,fun _ d => d.property,⟨1,one_pos,by simp⟩,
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

/-- With the former A11 the remaining 25 predicates permit this laboratory.
The stronger A11 excludes it for every choice of label by
`IdentityControls.excluded`. -/
theorem sectorwise_counterexample :
    formerOperational ∧ physical ∧ ¬ QuantumTheory.Reconstructed O 2 := by
  refine ⟨laboratories,observations,?_⟩
  rw [same]
  exact failure family

end
end FromAxioms.ReconstructionObstruction
