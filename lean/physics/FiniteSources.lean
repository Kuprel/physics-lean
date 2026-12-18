import physics.MeasuredOrigins
import physics.ReducedLaboratories
import physics.FiniteLaboratories
import physics.FiniteControls
import physics.FiniteRecords

namespace Theory
noncomputable section
open Set StateCount QuantumTheory Laboratory Reconstruction Axioms
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

namespace FiniteData
/-- Pure-state paths for the bit in every calibrated presentation. -/
def BitTransport : Prop :=
  ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
  observed m.D = O → ClosedControls.actual m ρ → PureTransport ρ m.reduction.states

/-- It is enough to start every path at the same double-pole preparation. -/
def PairTransport : Prop :=
  ∀ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
  observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
  ∀ K, Coordinates s.model K → PairOperators.FromPole (s.model.states K) (s.model.changes K)

/-- The same two-port operation at each compatible register orientation. -/
def RegisterAction : Prop :=
  ∀ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
  observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
  ∀ K, Coordinates s.model K → ∀ J, PairGates.Orientation J →
    ⇑J '' s.model.states K = TwoBits.qubitPairs →
    A16 (tables s.m.L) (observed s.m.D)
      (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
      (s.model.changes K) J

variable (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
  (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
local notation "D₀" => devices O d a1 a7 a8 a3 a9
local notation "L₀" => labs O d a1 a7 a8 a3 a9

/-- The same registered outcomes supply each use of the one-bit
coordinate construction, regardless of which origin is chosen. -/
theorem recorded_outcomes
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f)) :
    JointOutcomes.Available D₀ := by
  intro k hk
  refine ⟨units O d a1 a7 a8 a3 a9 hk (by decide),?_⟩
  intro e he f hf
  change A3 (observed D₀ (k*2)) (JointOutcomes.table L₀ hk (by decide) e f)
  rw [same O d a1 a7 a8 a3 a9]
  exact cells k hk e he f hf

/-- Use the reference bit of the actual pair experiment in BitCoordinates and A6. -/
def comparison := LaboratoryPairs.experiment D₀
  (units O d a1 a7 a8 a3 a9 (a := 2) (b := 2) (by decide) (by decide))

local notation "E₀" => comparison O d a1 a7 a8 a3 a9
variable {n : ℕ} (p : Fin n → (O 2).effects)
  (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
  (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)

def reference : ReferenceBit.{0} F where
  T := tomography O d a9
  L := L₀
  D := D₀
  A := (observed D₀ 2).states
  J := (observed D₀ 4).states
  P := (O 2).effects
  U := (O 2).effects
  E := E₀
  n := n
  tests := p
  p i := (p i).val
  reads _ _ := rfl
  a4 := a4
  a5 := a5

local notation "R₀" => reference O d a1 a7 a8 a3 a9 p a4 a5
include p a4 a5

set_option maxHeartbeats 800000 in
/-- Construct a single apparatus for all the bit, pair and register conclusions. -/
theorem apparatus_of_reversible_pair
    (invertible : ModelOperations.Reversible (O 4))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables L₀) O)
    (omissions : TestExtension.Subspaces O) (nested : A21.finite O) :
    ∃ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ ∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b := by
  obtain ⟨c,ρ,closed⟩ := ReferenceBit.centered R₀ (same O d a1 a7 a8 a3 a9) a10
  let m : Measurements F := ⟨R₀,c⟩
  have original : observed m.D = O := same O d a1 a7 a8 a3 a9
  have records : JointOutcomes.Available m.D :=
    recorded_outcomes O d a1 a7 a8 a3 a9 cells
  let s := FiniteControls.apparatus m (by rw [original]; exact a6) records ρ
    (by rw [original]; exact invertible)
    closed (bitMotion m ρ original closed) (by rw [original]; exact a12)
    (by rw [original]; exact omissions) (by rw [original]; exact nested)
  exact ⟨s,original,fun _ _ _ _ => rfl⟩

set_option maxHeartbeats 800000 in
/-- The algebraic version suffices whenever the pair changes are known
to be reversible by any argument. It does not use closedness of the pair. -/
theorem reconstruction_of_reversible_pair
    (invertible : ModelOperations.Reversible (O 4)) (a2 : FiniteRecords.LargeBefore O)
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (pairMotion : PairTransport O d)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables L₀) O)
    (a13 : RegisterAction O d)
    (omissions : TestExtension.Subspaces O) (nested : A21.finite O) :
    (F 2).count = 4 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  obtain ⟨s,eq,matched⟩ := apparatus_of_reversible_pair O d a1 a7 a8 a3 a9 p a4 a5
    invertible cells a10 bitMotion a6 a12 omissions nested
  let E : Experiments F (O 2).changesˣ (O 4).changesˣ := {
    toApparatus := s
    before := by rw [eq]; exact a2
    pairMotion := pairMotion s eq matched
    on_register := a13 s eq matched }
  obtain ⟨dim,levels⟩ := Reconstruction.quantum_theory E
  constructor
  · change Module.finrank ℝ E.m.Space = 3 at dim
    rw [System.count,(PairTables.bitEquiv E.m.reduction.chart E.m.reduction.shape.2).finrank_eq,
      Module.finrank_prod,Module.finrank_self,dim]
  · rw [← eq]
    exact levels

set_option maxHeartbeats 800000 in
/-- Closure of the raw bit and pair devices
suffice. Inverse availability is a consequence for both systems.
The one-step subspace restriction follows from the finite one.
A2 need only be supplied at unbounded register sizes. The arbitrary
groupings used later are derived from binary tables and one detector. -/
theorem finite_quantum_reconstruction
    (pairClosed : ClosedControls.devices (O 4)) (a2 : FiniteRecords.LargeBefore O)
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (pairMotion : PairTransport O d)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables L₀) O)
    (a13 : RegisterAction O d)
    (omissions : TestExtension.Embeddings O) (nested : A21.finite O) :
    (F 2).count = 4 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  exact reconstruction_of_reversible_pair O d a1 a7 a8 a3 a9 p a4 a5
    (ClosedControls.devices.inverse pairClosed a1 a9) a2 cells a10 bitMotion pairMotion
    a6 a12 a13 ((TestExtension.embeddings_iff O nested).mp omissions) nested
end FiniteData
end
end Theory
