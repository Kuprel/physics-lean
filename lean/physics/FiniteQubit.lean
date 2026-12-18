import math.FiniteQubit
import physics.BitBall

namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory Laboratory Reconstruction Axioms
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise RealInnerProductSpace ComplexOrder

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
  (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
  {n : ℕ} (p : Fin n → (O 2).effects)
  (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
  (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
variable
    (pairClosed : ClosedControls.devices (O 4)) (a2 : ∀ n, 1 ≤ n → A2 (O (ManyTables.size n)))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table (labs O d a1 a7 a8 a3 a9) hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables (labs O d a1 a7 a8 a3 a9)) O)
    (omissions : TestExtension.Embeddings O) (nested : A21.finite O)

include p a4 a5 pairClosed a2 cells a10 bitMotion a6 a12 omissions nested

/-- Build the apparatus before choosing the pair paths and register controls. -/
theorem measured_apparatus :
    ∃ s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O ∧ ∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b := by
  exact apparatus_of_reversible_pair O d a1 a7 a8 a3 a9 p a4 a5
    (ClosedControls.devices.inverse pairClosed a1 a9) a2 cells a10 bitMotion
    a6 a12 ((TestExtension.embeddings_iff O nested).mp omissions) nested

local notation "apparatusExists" => measured_apparatus O d a1 a7 a8 a3 a9 p a4 a5
  pairClosed a2 cells a10 bitMotion a6 a12 omissions nested

/-- The dimension of the observed ball comes from the shared two-bit
experiment. The argument uses no register controls or pair motion. -/
theorem three_dimensional_bit_ball :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), BitBall.Represents (O 2) K := by
  obtain ⟨k,K,count,ball⟩ := bit_state_ball O d a1 a7 a8 a3 a9 p a4 a5
    a10 bitMotion a6 (BinarySubspaces.of_subspaces O ((TestExtension.embeddings_iff O nested).mp omissions))
  obtain ⟨s,-,-⟩ := apparatusExists
  let inv := ObservableReconstruction.invariant s.ρ s.stable
  let _ := ObservableControls.compact s.ρ inv s.m.reduction.shape s.a10
  let _ := ObservableControls.topological_group s.ρ inv s.m.reduction.shape
  obtain ⟨_,_,hk⟩ := model_meets_pair_hypotheses s.model
  have dim : Module.finrank ℝ s.m.Space = 3 := hk.dim.trans (hk.three SphereRecovery.turns_from_transitivity)
  rw [System.count,(PairTables.bitEquiv s.m.reduction.chart s.m.reduction.shape.2).finrank_eq,
    Module.finrank_prod,Module.finrank_self,dim] at count
  have eq : k = 3 := Nat.add_left_cancel count.symm
  subst k
  exact ⟨K,ball⟩

/-- The same measured preparations and tests have the qubit trace rule. -/
theorem bloch_ball_qubit :
    ∃ K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      BitBall.Represents (O 2) K ∧ BitBall.QubitReadings (O 2) K := by
  obtain ⟨K,ball⟩ := three_dimensional_bit_ball O d a1 a7 a8 a3 a9 p a4 a5
    pairClosed a2 cells a10 bitMotion a6 a12 omissions nested
  exact ⟨K,ball,ball.qubit⟩

open TwoBits

/-- A common chart for the two-bit probabilities. -/
def pairReadings (s : Apparatus.{0} F (O 2).changesˣ (O 4).changesˣ) : Prop :=
    ∃ (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : PairWigner.Chart), Coordinates s.model K ∧
      PairGates.Orientation J ∧ J '' s.model.states K = qubitPairs ∧
      ∀ f : Pair 2 →ᵃ[ℝ] ℝ, (∀ x ∈ s.model.states K, 0 ≤ f x ∧ f x ≤ 1) →
        ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, E.PosSemidef ∧
          (1 - E).PosSemidef ∧ ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
            X.trace = 1 → f (J.symm (blochPair X)) = (E * X).trace.re

/-- PureTransport on the pair supplies the additional paths. One orientation works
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
