import math.MatrixMotion
import physics.MatrixControlPaths
import physics.MatrixNormalized
import physics.MatrixReconstruction
import physics.NestedOmissions
import physics.NormalizedReconstruction
import physics.SlotExamples

set_option autoImplicit false

/-!
# The normalized reconstruction on the matrix family

The bit and pair presentations in P5 are universally quantified. Transfer
the actual controls to each such presentation using its faithful chart.
The controls and joint tables below are fixed before choosing the chart.
-/
namespace Theory.MatrixNormalized
noncomputable section
open Set QuantumCone QuantumOperations QuantumTheory Reconstruction Axioms
open FiniteData PairTables

theorem closed {n : ℕ} (hn : 1 ≤ n) : ClosedControls.devices (family n) :=
  MatrixMotion.closed hn (Apart.coords (Space n))

theorem bitMotion : BitTransport family := by
  intro m ρ same actual
  have chart := (ProbabilityChart.chart_states (m.L.tests 2).weight m.reduction.chart
    m.calibrated).1
  change BijOn _ (observed m.D 2).states _ at chart
  have actions := actual.2
  rw [same] at chart actions
  apply MatrixMotion.transport ρ (WeightedReachability.read m.reduction.chart)
    chart.image_eq chart.injOn m.reduction.shape.2
  intro f hf
  obtain ⟨g,rfl⟩ := (actions f).mp hf
  exact ⟨g,fun x _ => (congrArg Prod.snd
    (lift_eval m.reduction.chart m.reduction.shape.2 ρ g x)).symm⟩

open ThreeDimensions PairFromModel
open scoped Matrix.Norms.Elementwise

/-- The ambient matrix action need only agree with the affine changes
on preparations. The chart need not have an inverse off this set. -/
private theorem presented_motion {S : Set (Pair 2)} {D : Changes}
    (C : Space 4 →ₗ[ℝ] Pair 2) (image : ⇑C '' (family 4).states = S)
    (rep : PairExtensions.Presentation (family 4) C (linearMaps D))
    (inside : (interior S).Nonempty)
    (acts : ∀ g : D, ∀ z, PairOperators.linear D g z = g.val z) :
    PureTransport (PairOperators.linear D) S := by
  apply MatrixMotion.transport _ C image rep.faithful inside
  intro f hf
  obtain ⟨R,⟨T,hT,hR⟩,eq⟩ := rep.encode f hf
  refine ⟨⟨T,hT⟩,fun x hx => ?_⟩
  exact (acts ⟨T,hT⟩ (C x)).trans ((congrFun hR (C x)).trans (eq x hx))

/-- Extract a presentation without unfolding the matrix operations. -/
private theorem presented {F : ℕ → StateCount.System.{0}} {G H : Type} [Group G] [Group H]
    (s : Apparatus.{0} F G H) {K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)}
    (hk : QubitFromModel.Coordinates s.model K) :
    PairExtensions.Presentation (observed s.m.D 4)
      (pairTriple s.model.chart s.model.table K) (linearMaps (s.model.changes K)) :=
  PairOperators.presentation s.m.D s.m.reduction.chart s.m.reduction.shape.2 s.action K
    s.physical s.normalized_pair (fun g => funext (PairOperators.evaluation s.model hk g))

theorem pairMotion : PairTransport family data := by
  intro s same _ K hk
  let C := pairTriple s.model.chart s.model.table K
  have rep := (congrArg (fun O : Family quantumSystem =>
    PairExtensions.Presentation (O 4) C (linearMaps (s.model.changes K))) same).mp (presented s hk)
  have image : ⇑C '' (family 4).states = s.model.states K := by
    have base : (family 4).states = PairTables.normalized s.model.chart s.model.table :=
      (congrArg (fun O : Family quantumSystem => (O 4).states) same.symm).trans s.normalized_pair
    exact congrArg (Set.image C) base
  have inside := PairCenter.interior_products
    (pairStates_convex s.model.chart s.model.table K) hk.prepared
  have pole := QuantumLinks.double_pole_extreme
    (TwoBits.weight_nonneg_of_products hk.products) hk.prepared
  exact presented_motion C image rep inside (PairOperators.evaluation s.model hk) _ pole

theorem before : FiniteRecords.LargeBefore family := by
  apply FiniteRecords.large_before
  intro n _ g hg e he
  exact fun _ hx => he (ModelOperations.moves _ hg hx)

theorem omissions : TestExtension.Embeddings family := by
  apply (TestExtension.embeddings_iff _ NestedOmissions.quantum).mpr
  rw [← MatrixLabs.same_family]
  exact MatrixReconstruction.subspace

variable {n : ℕ} {p : Fin n → (family 2).effects} (D : Normalized family data p)
local notation "L₀" => FiniteData.labs family data D.weighted D.marginals D.ports
  D.frequencies D.determined
local notation "D₀" => FiniteData.devices family data D.weighted D.marginals D.ports
  D.frequencies D.determined

theorem cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (family k).effects, ∀ f ∈ (family 2).effects,
    A3 (family (k*2)) (JointOutcomes.table L₀ hk (by decide) e f) := by
  intro k hk
  have same := FiniteData.same family data D.weighted D.marginals D.ports D.frequencies D.determined
  have available : JointOutcomes.Recorded D₀ hk (by decide : 1 ≤ 2) := by
    apply JointOutcomes.of_full D₀ (FiniteData.units family data D.weighted D.marginals
      D.ports D.frequencies D.determined hk (by decide))
    rw [same]
    exact fun _ h => h
  unfold JointOutcomes.Recorded at available
  rw [same] at available
  exact available

theorem slots : IdleSlots (Laboratory.tables L₀) family :=
  RegisterExtension.standard_slots

/-- A concrete application of P5, including the count of the reference bit. -/
theorem reconstruction :
    (quantumSystem 2).count = 4 ∧ ∀ N, 1 ≤ N → Reconstructed family N := by
  obtain ⟨_,_,⟨D⟩⟩ := normalized
  exact D.finite_quantum_reconstruction (closed (by decide)) before (cells D)
    (closed (by decide)) bitMotion pairMotion MatrixControlPaths.bit.2.2 (slots D)
    omissions NestedOmissions.quantum

end
end Theory.MatrixNormalized
