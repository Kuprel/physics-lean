import math.BitBall
import physics.MeasuredBall

set_option maxHeartbeats 650000
namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory ModelOperations Reconstruction
open Axioms PairTables BitChart
open scoped RealInnerProductSpace

namespace Reconstruction.Measurements
variable {F : ℕ → System} (m : Measurements F)
variable {G : Type*} [Group G] (ρ : G →* (m.Space →L[ℝ] m.Space))
    (impl : ∀ g, PairTables.liftChange m.reduction.chart m.reduction.shape.2 ρ g ∈
      (observed m.D 2).changes)
    (motion : PureTransport ρ m.reduction.states)
    (complete : BitCompleteness (observed m.D 2))
    (faces : BinarySubspaces.ZeroFaces (observed m.D))

local notation "O" => observed m.D 2
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ m.Space))

include impl motion complete faces

/-- A chart with implemented bit actions suffices for the normalized
representation. No dynamics on joint systems is used. -/
theorem bit_state_ball :
    ∃ K : (F 2).Space →ᵃ[ℝ] E,
      (F 2).count = 1 + Module.finrank ℝ m.Space ∧ BitBall.Represents O K := by
  obtain ⟨T,ball,prob⟩ := m.ball_probabilities ρ impl motion complete faces
  let _ := m.span_nontrivial
  refine ⟨T.toAffineMap.comp (WeightedReachability.read m.reduction.chart).toAffineMap,?_,?_⟩
  · rw [System.count,(bitEquiv m.reduction.chart m.reduction.shape.2).finrank_eq,
      Module.finrank_prod,Module.finrank_self]
  · exact BitBall.represents_of_chart m.D m.reduction.chart m.reduction.shape.2 m.calibrated
      complete.approx complete.attain T ball prob

/-- One chart realizes the probability rules of all unit directions. -/
theorem pole_tests :
    ∃ K : (F 2).Space →ᵃ[ℝ] E, BitBall.Represents O K ∧ ∀ u : E, ‖u‖ = 1 →
      ∃ e ∈ (O).effects, ∀ z ∈ (O).states, e z = (1 + ⟪u, K z⟫) / 2 := by
  obtain ⟨K,_,rep⟩ := m.bit_state_ball ρ impl motion complete faces
  exact ⟨K,rep,BitBall.Represents.pole _ rep⟩
end Reconstruction.Measurements

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
  (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
  {n : ℕ} (p : Fin n → (O 2).effects)
  (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
  (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
local notation "refBit" => reference O d a1 a7 a8 a3 a9 p a4 a5
include p a4 a5

/-- The original bit preparations form a ball. All dimensions here
are measured, with one extra coordinate for the total weight. Neither
pair dynamics nor the dimension and register theorems are inputs. -/
theorem bit_state_ball
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (omissions : BinarySubspaces.ZeroFaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      (F 2).count = 1 + k ∧ BitBall.Represents (O 2) K := by
  obtain ⟨c,ρ,closed⟩ := ReferenceBit.centered refBit (same O d a1 a7 a8 a3 a9) a10
  let m : Measurements F := ⟨refBit,c⟩
  have original : observed m.D = O := same O d a1 a7 a8 a3 a9
  obtain ⟨K,count,rep⟩ := m.bit_state_ball ρ (fun g => (closed.2 _).mpr ⟨g,rfl⟩)
    (bitMotion m ρ original closed) (by rw [original]; exact a6)
    (by rw [original]; exact omissions)
  rw [original] at rep
  exact ⟨_,K,count,rep⟩

/-- Every unit direction has a physical pole test. The same chart
predicts all its readings, including on mixed preparations. -/
theorem pole_tests
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (omissions : BinarySubspaces.ZeroFaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      BitBall.Represents (O 2) K ∧ ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 →
        ∃ e ∈ (O 2).effects, ∀ z ∈ (O 2).states, e z = (1 + ⟪u, K z⟫) / 2 := by
  obtain ⟨k,K,_,h⟩ := bit_state_ball O d a1 a7 a8 a3 a9 p a4 a5
    a10 bitMotion a6 omissions
  exact ⟨k,K,h,BitBall.Represents.pole _ h⟩
end FiniteData
end
end Theory
