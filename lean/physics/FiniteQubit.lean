import math.FiniteQubit
import physics.BitBall

namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory Laboratory Reconstruction Axioms
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise RealInnerProductSpace ComplexOrder

namespace Reconstruction.Measurements

variable {F : ℕ → System} (m : Measurements F)
    {G : Type*} [Group G] (ρ : G →* (m.Space →L[ℝ] m.Space))
    (impl : ∀ g, PairTables.liftChange m.reduction.chart m.reduction.shape.2 ρ g ∈
      (observed m.D 2).changes)
    (closed : ClosedControls ρ) (motion : PureTransport ρ m.reduction.states)
    (complete : BitCompleteness (observed m.D 2)) (records : JointOutcomes.Available m.D)
    (faces : MeasurementMixtures.Faces (observed m.D))
    (idle : IdlePair (tables m.L) (observed m.D))

include impl closed motion complete records faces idle

/-- The dimension uses no global inverse law for pair devices. Each local
product is already a unit, since its two single-bit factors are. -/
theorem pair_dimension : Module.finrank ℝ m.Space = 3 := by
  let stable := stable_of_lifts _ _ _ m.reduction.image ρ impl
  let inv := ObservableReconstruction.invariant ρ stable
  let _ := ObservableControls.compact ρ inv m.finite_shape closed
  let _ := ObservableControls.topological_group ρ inv m.finite_shape
  let A := FiniteControls.pair m complete records
  obtain ⟨π,⟨joint,_⟩,_⟩ := local_representation (observed m.D) (tables m.L)
    m.reduction.chart m.reduction.shape.2 ρ impl idle
  have locality : PairTables.LocalChanges m.reduction.chart (Laboratory.pair m.L)
      m.reduction.shape.2 A ρ := fun g h => ⟨π (g,h),joint g h⟩
  let M := m.pair_model ρ stable A motion complete records faces locality
  obtain ⟨_,_,hk⟩ := model_meets_pair_hypotheses M
  exact hk.dim.trans (hk.three SphereRecovery.turns_from_transitivity)

/-- The physical state ball in the measured coordinates. No actions on
larger registers, pair paths or extensions along faces are used. -/
theorem three_dimensional_bit_ball :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (observed m.D 2) K := by
  rw [← m.pair_dimension ρ impl closed motion complete records faces idle]
  obtain ⟨K,_,ball⟩ := m.bit_state_ball ρ impl motion complete (BinarySubspaces.of_faces _ faces)
  exact ⟨K,ball⟩

theorem bloch_ball_qubit :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (observed m.D 2) K ∧ BitBall.QubitReadings (observed m.D 2) K := by
  obtain ⟨K,ball⟩ := m.three_dimensional_bit_ball ρ impl closed motion complete records faces idle
  exact ⟨K,ball,ball.qubit⟩
end Reconstruction.Measurements

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
  (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
  {n : ℕ} (p : Fin n → (O 2).effects)
  (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
  (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
variable
    (pairClosed : ClosedControls.devices (O 4))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table (labs O d a1 a7 a8 a3 a9) hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (idleRule : IdlePair (tables (labs O d a1 a7 a8 a3 a9)) O)
    (omissions : TestExtension.Embeddings O) (nested : A19.finite O)

include p a4 a5 cells a10 bitMotion a6 idleRule

set_option maxHeartbeats 650000 in
/-- Construct the chart and the bit group from the laboratory. The only
face assumptions concern preparations and tests. -/
theorem three_dimensional_bit_ball (faces : MeasurementMixtures.Faces O) :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), BitBall.Represents (O 2) K := by
  let refBit := reference O d a1 a7 a8 a3 a9 p a4 a5
  obtain ⟨c,ρ,closed⟩ := ReferenceBit.centered refBit (same O d a1 a7 a8 a3 a9) a10
  let m : Measurements F := ⟨refBit,c⟩
  have orig : observed m.D = O := same O d a1 a7 a8 a3 a9
  have records : JointOutcomes.Available m.D :=
    recorded_outcomes O d a1 a7 a8 a3 a9 cells
  have h := m.three_dimensional_bit_ball ρ (fun g => (closed.2 _).mpr ⟨g,rfl⟩)
    closed.1 (bitMotion m ρ orig closed) (by rw [orig]; exact a6)
    records (by rw [orig]; exact faces) (by rw [orig]; exact idleRule)
  rwa [orig] at h

/-- The same measured preparations and tests have the qubit trace rule. -/
theorem bloch_ball_qubit (faces : MeasurementMixtures.Faces O) :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (O 2) K ∧ BitBall.QubitReadings (O 2) K := by
  obtain ⟨K,ball⟩ := three_dimensional_bit_ball O d a1 a7 a8 a3 a9 p a4 a5
    cells a10 bitMotion a6 idleRule faces
  exact ⟨K,ball,ball.qubit⟩

include pairClosed omissions nested

/-- Build the apparatus before choosing the pair paths and register controls. -/
theorem measured_apparatus :
    ∃ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ ∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b := by
  exact apparatus_of_reversible_pair O d a1 a7 a8 a3 a9 p a4 a5
    (ClosedControls.devices.inverse pairClosed a1 a9) cells a10 bitMotion
    a6 idleRule ((TestExtension.embeddings_iff O nested).mp omissions) nested

local notation "apparatusExists" => measured_apparatus O d a1 a7 a8 a3 a9 p a4 a5
  pairClosed cells a10 bitMotion a6 idleRule omissions nested

open TwoBits

/-- A common chart for the two-bit probabilities. -/
def pairReadings (s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ) : Prop :=
    ∃ (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : PairWigner.Chart), Coordinates s.model K ∧
      PairGates.Orientation J ∧ J '' s.model.states K = qubitPairs ∧
      ∀ f : Pair 2 →ᵃ[ℝ] ℝ, (∀ x ∈ s.model.states K, 0 ≤ f x ∧ f x ≤ 1) →
        ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, E.PosSemidef ∧
          (1 - E).PosSemidef ∧ ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
            X.trace = 1 → f (J.symm (blochPair X)) = (E * X).trace.re

/-- Transport from one double pole supplies all the pair paths. One orientation works
for all affine tests, and each test has one effect valid on every state. -/
theorem pair_trace_rule
    (pairMotion : PairTransport O d) :
    ∃ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) ∧
      pairReadings O s := by
  refine Exists.elim apparatusExists (fun s data => ?_)
  refine ⟨s,data.1,data.2,?_⟩
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  exact OperationalOdds.pair_readings s.model s.extend
    (fun K hk => PairOperators.paths s.model hk (pairMotion s data.1 data.2 K hk))
end FiniteData
end
end Theory
