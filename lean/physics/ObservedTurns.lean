import math.ObservedTurns
import physics.MeasuredBall
import physics.MeasuredOrigins

open Theory.Axioms

namespace Theory
noncomputable section
open Set Matrix ThreeDimensions Turns G2Form SphereWeights SphereFrame
  StateCount Laboratory Reconstruction QuantumTheory ManyTables Axioms
open scoped Matrix.Norms.Elementwise

namespace ObservedTurns

variable {n : ℕ} (G : Set (Mat n))

section Device

open ObservableControls BitCoords
variable {F : ℕ → System.{0}} (m : Measurements.{0} F) {D : Type} [Group D]
    (ρ : D →* (m.Space →L[ℝ] m.Space))

/-- A common chart for the preparations, the chosen pure state and all
the actual devices. The coordinate count includes one weight. -/
structure Chart (a : m.Space) (K : m.Space ≃ᵃ[ℝ] (Coord n → ℝ)) : Prop where
  dim : Module.finrank ℝ m.Space = n + 1
  count : StateCount.K F 2 = n + 2
  even : Even n
  lower : 2 ≤ n
  ball : K '' m.reduction.states = TwoBits.unitBall n
  atPole : K a = pole n
  change : ∀ g v, K (ρ g v) = coordMatrix ρ K g *ᵥ K v
  group : BitGroup (range (coordMatrix ρ K))

/-- Only the image of the devices needs a compact topology. Returning
from that image to device names preserves every coordinate matrix. -/
theorem chart (closed : ClosedControls.actual m ρ) (motion : PureTransport ρ m.reduction.states)
    (complete : BitCompleteness (observed m.D 2))
    (records : JointOutcomes.Available m.D) (rem : MeasurementMixtures.Faces (observed m.D))
    {a : m.Space} (ha : a ∈ m.reduction.states.extremePoints ℝ) :
    ∃ (k : ℕ) (K : m.Space ≃ᵃ[ℝ] (Coord k → ℝ)), Chart m ρ a K := by
  have stable := FiniteControls.stable m ρ closed
  let inv := ObservableReconstruction.invariant ρ stable
  let σ := ObservableControls.action ρ inv
  let _ := ObservableControls.compact ρ inv m.finite_shape closed.1
  let _ := ObservableControls.topological_group ρ inv m.finite_shape
  have hs (g) : σ g '' m.reduction.states ⊆ m.reduction.states := by
    obtain ⟨u,hu⟩ := (same_actions ρ inv).subset (mem_range_self g)
    change ρ u = σ g at hu
    rw [← hu]
    exact stable u
  let faces := CompleteReadouts.faces m.D rem (m.bit complete)
    (JointOutcomes.append m.D records _)
  obtain ⟨k,K,c,dim,count,h₀,fixed,ball,hp,group⟩ :=
    exists_coord_chart σ (fun v => (continuous_action ρ inv).clm_apply continuous_const)
      _ m.compact_span m.convex_span m.finite_shape.2 hs
      (ObservableControls.reconstruction ρ inv motion).2
      (BinaryDiscrimination.sure_yes m.D m.reduction.chart complete m.calibrated
        (BinarySubspaces.of_faces _ rem))
      F (tables m.L) faces m.reduction.chart ha
  let matrixOf := fun f : m.Space →L[ℝ] m.Space =>
    LinearMap.toMatrix' (K.linear.toLinearMap ∘ₗ f.toLinearMap ∘ₗ K.linear.symm.toLinearMap)
  have image : range (coordMatrix σ K) = range (coordMatrix ρ K) := by
    change range (matrixOf ∘ σ) = range (matrixOf ∘ ρ)
    rw [range_comp,range_comp,same_actions ρ inv]
  rw [image] at group
  have center (g : D) : ρ g c = c := by
    obtain ⟨u,hu⟩ := (same_actions ρ inv).symm.subset (mem_range_self g)
    rw [← hu]
    exact fixed u
  have even := (Spread.even_of_bit_count (StateCount.K F)
    (count_multiplies F (tables m.L)) (count_increases F faces) (n := k) count).1
  have low := two_le_of_bitGroup group
  refine ⟨k,K,dim,count,even,?_,ball,hp,coordMatrix_mulVec ρ K h₀ center,group⟩
  obtain ⟨r,hr⟩ := even
  omega

/-- Every pure preparation can serve as the pole, and one exists. -/
def AtEveryPole (property : ∀ {k : ℕ}, Set (Mat k) → Prop) : Prop :=
  (m.reduction.states.extremePoints ℝ).Nonempty ∧
    ∀ a ∈ m.reduction.states.extremePoints ℝ,
      ∃ (k : ℕ) (K : m.Space ≃ᵃ[ℝ] (Coord k → ℝ)), Chart m ρ a K ∧
        let B := range (coordMatrix ρ K)
        core B ⊆ B ∧ property (core B)

theorem AtEveryPole.next {P Q : ∀ {k : ℕ}, Set (Mat k) → Prop}
    (h : AtEveryPole m ρ P)
    (step : ∀ {k} (A : Set (Mat k)), TransitiveRotations A → Even k → P A → Q A) :
    AtEveryPole m ρ Q := by
  refine ⟨h.1,fun a ha => ?_⟩
  obtain ⟨k,K,hk,sub,hp⟩ := h.2 a ha
  exact ⟨k,K,hk,sub,step _ hk.group.core.1 hk.even hp⟩

variable (closed : ClosedControls.actual m ρ) (motion : PureTransport ρ m.reduction.states)
    (complete : BitCompleteness (observed m.D 2))
    (records : JointOutcomes.Available m.D) (faces : MeasurementMixtures.Faces (observed m.D))

include closed motion complete records faces

/-- The tests on faces suffice. Extending and restricting transformations
enter later, for the pair. -/
theorem rotation_weights : AtEveryPole m ρ Weights := by
  refine ⟨m.compact_span.extremePoints_nonempty (m.finite_shape.2.mono interior_subset),
    fun a ha => ?_⟩
  obtain ⟨k,K,hk⟩ := chart m ρ closed motion complete records faces ha
  exact ⟨k,K,hk,hk.group.core.2,reduce _ hk.group hk.even⟩

/-- The classification applies to the connected part of the device image. -/
theorem rotation_groups : AtEveryPole m ρ Groups :=
  AtEveryPole.next m ρ (rotation_weights m ρ closed motion complete records faces)
    fun A h even weights => classify A h even weights

/-- Stabilizers are computed in the very same group. -/
theorem stabilizers : AtEveryPole m ρ Poles :=
  AtEveryPole.next m ρ (rotation_groups m ρ closed motion complete records faces)
    fun A h _ groups => poles A h groups

/-- Every joint model with the stated face dimension and independent
pole turns must obey the dimension bound. -/
theorem pair_bound : AtEveryPole m ρ PairBound :=
  AtEveryPole.next m ρ (stabilizers m ρ closed motion complete records faces)
    fun A _ _ h => bound A h
end Device

variable {F : ℕ → System.{0}} (O : Family F)

/-- A realization in terms of the given family and its own devices. -/
def Measured (property : ∀ {k : ℕ}, Set (Mat k) → Prop) : Prop :=
  ∃ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
    observed m.D = O ∧ ClosedControls.actual m ρ ∧ AtEveryPole m ρ property

end ObservedTurns

namespace FiniteData
open ObservedTurns
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
    (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
    (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
    {n : ℕ} (p : Fin n → (O 2).effects)
    (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
    (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table (labs O d a1 a7 a8 a3 a9) hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (omissions : MeasurementMixtures.Faces O)

include p a4 a5 cells a10 bitMotion a6 omissions

/-- Recover the weighted chart and all the controls from the full laboratory. -/
private theorem with_devices {P : ∀ {k : ℕ}, Set (Mat k) → Prop}
    (f : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      ClosedControls.actual m ρ → PureTransport ρ m.reduction.states →
      BitCompleteness (observed m.D 2) → JointOutcomes.Available m.D →
      MeasurementMixtures.Faces (observed m.D) → AtEveryPole m ρ P) :
    Measured O P := by
  let refBit := reference O d a1 a7 a8 a3 a9 p a4 a5
  obtain ⟨c,ρ,closed⟩ := ReferenceBit.centered refBit (same O d a1 a7 a8 a3 a9) a10
  let m : Measurements F := ⟨refBit,c⟩
  have orig : observed m.D = O := same O d a1 a7 a8 a3 a9
  have records : JointOutcomes.Available m.D := by
    intro k hk
    refine ⟨units O d a1 a7 a8 a3 a9 hk (by decide),?_⟩
    intro e he f hf
    change A3 (observed m.D (k*2)) (JointOutcomes.table (labs O d a1 a7 a8 a3 a9) hk (by decide) e f)
    rw [orig]
    exact cells k hk e he f hf
  refine ⟨m,ρ,orig,closed,?_⟩
  exact f m ρ closed (bitMotion m ρ orig closed)
    (by rw [orig]; exact a6) records (by rw [orig]; exact omissions)

theorem bit_weights : Measured O Weights :=
  with_devices O d a1 a7 a8 a3 a9 p a4 a5 cells a10 bitMotion a6 omissions
    (fun m ρ => rotation_weights m ρ)

theorem sphere_groups : Measured O Groups :=
  with_devices O d a1 a7 a8 a3 a9 p a4 a5 cells a10 bitMotion a6 omissions
    (fun m ρ => rotation_groups m ρ)

theorem pole_stabilizers : Measured O Poles :=
  with_devices O d a1 a7 a8 a3 a9 p a4 a5 cells a10 bitMotion a6 omissions
    (fun m ρ => stabilizers m ρ)

theorem measured_pair_bound : Measured O PairBound :=
  with_devices O d a1 a7 a8 a3 a9 p a4 a5 cells a10 bitMotion a6 omissions
    (fun m ρ => pair_bound m ρ)
end FiniteData
end
end Theory
