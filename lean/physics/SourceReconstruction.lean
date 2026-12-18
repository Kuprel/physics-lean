import math.SourceReconstruction
import physics.MeasuredBit
import physics.OperationConditions
import physics.MeasuredRegisters
import physics.PairOmissions

open Theory.OperationalProperties

namespace Theory.Reconstruction
open StateCount ModelOperations QubitFromModel QuantumTheory ThreeDimensions
open PairFromModel Matrix TwoBits Turns
noncomputable section

/-- The cone already has addition and nonnegative scaling. -/
theorem preparations {S : StateCount.System} (w : Apart.Weight S) (O : Operations S.Space)
    (h : O.states = Apart.base w) : Axioms.A1 O := by
  unfold Axioms.A1
  rw [h]
  exact Apart.base_convex w

/-- The mixed state and the composite test can be constructed
independently. No other laboratory structure is used. -/
theorem prepare_then_test {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (mix : Axioms.A1 O)
    (test : Axioms.A2 O) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {x y : W} (hx : x ∈ O.states) (hy : y ∈ O.states)
    {f g : Module.End ℝ W} (hf : f ∈ O.changes) (hg : g ∈ O.changes)
    {e : Module.Dual ℝ W} (he : e ∈ O.effects) :
    a • x + b • y ∈ O.states ∧ e ∘ₗ (f ∘ₗ g) ∈ O.effects ∧
      e (f (g (a • x + b • y))) = a * e (f (g x)) + b * e (f (g y)) :=
  ⟨mix hx hy ha hb hab, test _ (composes O _ hf _ hg) _ he, by simp [smul_eq_mul]⟩

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V}

open Theory.Laboratory

omit [FiniteDimensional ℝ V] in
theorem exact_of_limits (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
    (D : Dynamics L) (a7 : Axioms.A7 (observed D 2))
    (closed : TestLimits (observed D 2)) (cal : Calibrated T L C) :
    Laboratory.ExactBitTests L C :=
  exact_of_available T L C D (available_of_limits (observed D 2) a7 closed) cal

section Project
open Theory.Laboratory Theory.Symmetries Theory.BitCoords
open Theory.PairTables Theory.Reconstruction
variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  (h4 : PurePaths ρ S) (h5 : Laboratory.ExactBitTests L C) (one : Single L C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 (chart_mix C) cont stable h4
  (Laboratory.unique L C one h5)
  (Laboratory.positive L C (fun e he _ h => h _ (h5 e he))) faces same action locality

/-- Laboratory version. The base hypothesis is automatic for observed
systems. This exposes all the existing stronger laboratory assumptions,
including exact bit tests. -/
theorem from_exact_data (D : Dynamics L) (rem : TestExtension.Subspaces (observed D))
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K → MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : Axioms.IdleExtensions (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] [CompactSpace G] in
theorem paths_of_sector (reach : Axioms.PureTransport ρ S)
    (lift : LiftPaths ρ) : PurePaths ρ S := by
  intro x hx y hy
  obtain ⟨u,hu,eq⟩ := reach x hx y hy
  obtain ⟨g,hg,eg⟩ := lift u hu
  exact ⟨g,hg,by rw [eg]; exact eq⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem compact_controls (closed : Axioms.ClosedControls ρ)
    (bounded : Bornology.IsBounded (Set.range ρ)) : IsCompact (Set.range ρ) :=
  Metric.isCompact_of_isClosed_isBounded closed bounded
end Project

section SourceProof
open Theory.Laboratory Theory.Symmetries Theory.BitCoords
open Theory.PairTables Theory.Reconstruction
variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  (reach : Axioms.PureTransport ρ S)
  (lift : LiftPaths ρ)
  (D : Dynamics L) (a6 : Axioms.BitCompleteness (observed D 2))
  (cal : Calibrated T L C) (rem : TestExtension.Subspaces (observed D))
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 (chart_mix C) cont stable
  (paths_of_sector reach lift)
  (BinaryDiscrimination.sure_yes D C a6 cal (BinarySubspaces.of_subspaces _ rem))
  (positive_of_approximation T L C D a6.approx cal) faces same action locality

/-- Alternative for an independently chosen chart and a control group
with a supplied path lift. The measured route below needs neither. -/
theorem quantum_theory_of_lift
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K → MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : Axioms.IdleExtensions (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle
end SourceProof
end
end Theory.Reconstruction

namespace Theory.Reconstruction
noncomputable section
open StateCount Laboratory PairTables QubitFromModel ThreeDimensions
open PairFromModel QuantumTheory ManyTables Axioms
open scoped Matrix.Norms.Elementwise

universe u

/-- Start from one sharp bit readout, form products and restrict tests to
successive faces. Neither extending nor restricting controls is needed. -/
theorem Measurements.proper_level_faces {F : ℕ → System} (m : Measurements F)
    (a6 : BitCompleteness (observed m.D 2)) (outcomes : JointOutcomes.Available m.D)
    (rem : MeasurementMixtures.Faces (observed m.D)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ (observed m.D (k+1)).effects, ∃ j,
      OmissionFace (observed m.D k) (observed m.D (k+1)) p j ∧
      ∃ x ∈ (observed m.D (k+1)).states, p x = 1 :=
  CompleteReadouts.witnessed _ rem (m.bit a6)
    (JointOutcomes.append m.D outcomes _) k hk

/-- Agreement on the preparation basis extends to every correlated input.
Only the two-bit recording is needed for this comparison. -/
theorem Measurements.comparePair {F : ℕ → System} (m : Measurements F)
    (complete : BitCompleteness (observed m.D 2))
    (units : LaboratoryPairs.Units m.L (a := 2) (b := 2) (by decide) (by decide))
    (record : JointOutcomes.Recorded m.D (a := 2) (b := 2) (by decide) (by decide)) :
    let bit := m.bit complete
    let pair := JointOutcomes.joint m.D units bit bit record
    PairRecords.Matches m.D bit pair.toCoupling ∧
    ∀ (z : (observed m.D 4).states) i j,
      pair.E.both z i j = PairRecords.cell m.D bit i j z.val := by
  intro bit pair
  have agree : PairRecords.Matches m.D bit pair.toCoupling :=
    fun k i j => (ProductLimits.read ((Laboratory.pair m.L).table (PairRecords.probes m.L k))
      (bit.p i) (bit.p j)).symm
  exact ⟨agree,PairRecords.everywhere _ _ _ agree⟩

/-- With an implemented action in a given chart, idle extensions on the
two sides realize independent local changes. -/
theorem locality_of_idle {F : ℕ → System} {T : Tomography F} {L : Labs T} (D : Dynamics L)
    {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G] [Group H]
    {S : Set V} (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
    (ρ : G →* (V →L[ℝ] V)) (action : PairAction C (Laboratory.pair L) H)
    (bit : ∀ g, liftChange C hi ρ g ∈ (observed D 2).changes)
    (physical : PairOperators.Realizes D C action)
    (idle : IdleExtensions (tables L) (observed D)) :
    LocalChanges C (Laboratory.pair L) hi action ρ :=
  PairOperators.locality D C hi action (idle.1 0) idle.2 bit physical

/-- Laboratory data before any dimension count. The bit, its chart and
its complete readout are built from the same finite experiment. -/
structure Apparatus (F : ℕ → System) (G H : Type*) [Group G] [Group H] where
  m : Measurements.{u} F
  ρ : G →* (m.Space →L[ℝ] m.Space)
  stable : ∀ g, ρ g '' m.reduction.states ⊆ m.reduction.states
  a10 : ClosedControls ρ
  a11 : PureTransport ρ m.reduction.states
  a6 : BitCompleteness (observed m.D 2)
  rem : TestExtension.Subspaces (observed m.D)
  outcomes : JointOutcomes.Available m.D
  action : PairAction m.reduction.chart (Laboratory.pair m.L) H
  bitControl : ∀ g, liftChange m.reduction.chart m.reduction.shape.2 ρ g ∈ (observed m.D 2).changes
  physical : PairOperators.Realizes m.D m.reduction.chart action
  restrict : PairOmissions.RestrictsTwice (observed m.D)
  a2 : ∀ n, 1 ≤ n → A2 (observed m.D (size n))
  idle : IdleExtensions (tables m.L) (observed m.D)

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H]

namespace Apparatus
variable (s : Apparatus F G H)

theorem append : CompleteReadouts.Append (observed s.m.D) (s.m.bit s.a6) :=
  JointOutcomes.append s.m.D s.outcomes _

def joint := JointOutcomes.pair s.m.D s.outcomes (s.m.bit s.a6)

theorem comparePair : PairRecords.Matches s.m.D (s.m.bit s.a6) s.joint.toCoupling :=
  (s.m.comparePair s.a6 (s.outcomes 2 (by decide)).1 (s.outcomes 2 (by decide)).2).1

theorem yes : BitAxioms.SureYesIsUnique s.m.reduction.states :=
  BinaryDiscrimination.sure_yes s.m.D s.m.reduction.chart s.a6 s.m.calibrated (BinarySubspaces.of_subspaces _ s.rem)

/-- The orbit of the measured pure bit states is determined by the controls. -/
theorem single : OneSector s.m.reduction.states (ControlAssumptions.controlOrbit s.ρ) :=
  s.a11.single

theorem locality : LocalChanges s.m.reduction.chart (Laboratory.pair s.m.L)
    s.m.reduction.shape.2 s.action s.ρ :=
  locality_of_idle s.m.D _ _ s.ρ s.action s.bitControl s.physical s.idle

theorem normalized_pair : (observed s.m.D 4).states =
    PairTables.normalized s.m.reduction.chart (Laboratory.pair s.m.L) := by
  have h := CalibratedPair.total s.m.D _ s.joint.toCoupling s.m.reduction.chart s.m.calibrated
    (PairRecords.products s.m.D _ s.joint.toCoupling s.comparePair)
  change {x ∈ (F 4).cone | (s.m.L.tests 4).total x = 1} = _
  rw [h]
  rfl

def model :=
  ObservableReconstruction.model s.ρ s.m.reduction.chart s.m.reduction.shape s.stable
    s.action s.a11 s.m.D s.a6 s.m.calibrated
    (CompleteReadouts.faces s.m.D (TestExtension.faces _ s.rem) (s.m.bit s.a6) s.append)
    (Classical.choose (CalibratedPair.pair_face s.m.D _ s.joint s.m.reduction.chart
      s.m.calibrated s.rem (PairRecords.products s.m.D _ s.joint.toCoupling s.comparePair)))
    s.locality s.yes

/-- The pole is the first measured outcome in the very same readout. -/
theorem measured : homog s.m.reduction.chart s.model.shared.test =
    (s.m.bit s.a6).p 0 :=
  (Classical.choose_spec (CalibratedPair.pair_face s.m.D _ s.joint s.m.reduction.chart
    s.m.calibrated s.rem (PairRecords.products s.m.D _ s.joint.toCoupling s.comparePair))).2.2

theorem extend (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates s.model K) :
    SwapCnot.Extends (s.model.states K) (linearMaps (s.model.changes K)) :=
  PairOmissions.extension s.m.D _ s.joint s.m.reduction.chart s.m.calibrated
    s.model.shared s.measured K hk.ball hk.pole_eq s.rem s.restrict s.comparePair
    (PairOperators.presentation s.m.D _ _ s.action K s.physical s.normalized_pair
      (fun g => funext (PairOperators.evaluation s.model hk g)))
end Apparatus

/-- The pair controls and recorded register experiments use the model
just constructed, including the actual measured axes. -/
structure Experiments (F : ℕ → System) (G H : Type*) [Group G] [Group H]
    extends Apparatus.{u} F G H where
  pairA11 : ∀ K, Coordinates toApparatus.model K →
    PureTransport (PairOperators.linear (toApparatus.model.changes K))
      (toApparatus.model.states K)
  ports : ∀ K : m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates toApparatus.model K →
    ∀ J, PairGates.Orientation J → ⇑J '' toApparatus.model.states K = TwoBits.qubitPairs →
      MeasuredRegisters.Ports m.D (SiteAxes.sites m.reduction.chart m.reduction.shape.2 K J)
        (toApparatus.model.changes K) J

variable (E : Experiments F G H)

theorem Experiments.paths (K : E.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates E.model K) :
    QuantumLinks.PairPaths (E.model.states K) (E.model.changes K) :=
  PairOperators.paths E.model hk (E.pairA11 K hk)

/-- Exact tests and their compact set of readings are conclusions at
every positive level, including the bit itself. -/
theorem reconstructed_readings :
    Module.finrank ℝ E.m.Space = 3 ∧ ∀ N, 1 ≤ N →
      Reconstructed (observed E.m.D) N ∧ TestLimits (observed E.m.D N) ∧
      BitTestLimits.ClosedTests (observed E.m.D N) ∧ measurement_mixtures (observed E.m.D N) ∧
      IsCompact (LaboratoryCalibration.readings (observed E.m.D N) '' (observed E.m.D N).effects) := by
  refine ReadoutReconstruction.all_levels E.m.D E.ρ E.m.reduction.chart E.m.reduction.shape
    E.stable E.action E.a11 E.a6 E.m.calibrated E.rem
    (E.m.bit E.a6) E.append E.joint
    (PairRecords.products E.m.D _ E.joint.toCoupling E.comparePair)
    E.locality E.a10 E.a2 E.extend E.paths ?_ E.idle
  intro K hk J ho hj
  exact MeasuredRegisters.records E.m.D _ hk.ball
    (SiteAxes.aligned E.m.reduction.chart E.m.reduction.shape.2 K J) (E.ports K hk J ho hj)

/-- Public reconstruction from the finite measurements and remaining
laboratory conditions. There is no topology on the original device names. -/
theorem quantum_theory :
    Module.finrank ℝ E.m.Space = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed E.m.D) N := by
  obtain ⟨dim,levels⟩ := reconstructed_readings E
  exact ⟨dim,fun N hn => (levels N hn).1⟩
end
end Theory.Reconstruction
