import FromAxioms.MeasuredBit
import FromAxioms.MeasuredRegisters
import FromAxioms.PairOmissions

/-! # Finite reconstruction from measured probabilities and observable controls -/
namespace FromAxioms.Reconstruction
open StateCount ModelOperations QubitFromModel QuantumTheory ThreeDimensions
open PairFromModel Matrix TwoBits Turns
noncomputable section

/-- The cone already has addition and nonnegative scaling. -/
theorem preparations {S : StateCount.System} (w : Apart.Weight S) (O : Operations S.Space)
    (h : O.states = Apart.base w) : SourceNode.A1 O := by
  unfold SourceNode.A1
  rw [h]
  exact Apart.base_convex w

/-- Composition is part of the Submonoid type, even before any
reconstruction hypotheses are supplied. -/
theorem composes {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V) :
    SourceNode.A2 (O.changes : Set (Module.End ℝ V)) :=
  fun _ hf _ hg => O.changes.mul_mem hf hg

/-- The mixed state and the composite test can be constructed
independently. No other laboratory structure is used. -/
theorem prepare_then_test {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (mix : SourceNode.A1 O) (seq : SourceNode.A2 (O.changes : Set (Module.End ℝ W)))
    (test : SourceNode.A3 O) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {x y : W} (hx : x ∈ O.states) (hy : y ∈ O.states)
    {f g : Module.End ℝ W} (hf : f ∈ O.changes) (hg : g ∈ O.changes)
    {e : Module.Dual ℝ W} (he : e ∈ O.effects) :
    a • x + b • y ∈ O.states ∧ e ∘ₗ (f ∘ₗ g) ∈ O.effects ∧
      e (f (g (a • x + b • y))) = a * e (f (g x)) + b * e (f (g y)) :=
  ⟨mix hx hy ha hb hab, test _ (seq _ hf _ hg) _ he, by simp [smul_eq_mul]⟩

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V}
/-- Physical hypotheses in the original laboratory coordinates. The
shared lemmas also apply to arbitrary sets of states and readings. -/
def TestLimits {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) : Prop :=
  UniformClosure O.states O.effects

def OneSector {I : Type*} (S : Set V) (sector : V → I) : Prop :=
  ConstantLabel (S.extremePoints ℝ) sector

open FromAxioms.Laboratory

def Calibrated (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S) : Prop :=
  UnitOnBase (L.tests 2).weight C

theorem chart_mix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : Set W} {A : StateCount.System} (C : WeightedChart A R) : Convex ℝ R :=
  convex_of_image (A := A) C.coords C.image

omit [FiniteDimensional ℝ V] in
theorem exact_of_limits (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
    (D : Dynamics L) (a12 : SourceNode.A12 (observed D 2))
    (closed : TestLimits (observed D 2)) (cal : Calibrated T L C) :
    Laboratory.ExactBitTests L C :=
  exact_of_available T L C D (available_of_limits (observed D 2) a12.approx closed) cal

section Project
open FromAxioms.Laboratory FromAxioms.Symmetries FromAxioms.BitCoords
open FromAxioms.PairTables FromAxioms.Reconstruction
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
    (idle : SourceNode.A13 (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle


/-- A path in the image needs a reachable representative in the chosen
group presentation. This is automatic for the image presentation. -/
def LiftPaths (ρ : G →* (V →L[ℝ] V)) : Prop :=
  ∀ u : Set.range ρ, Joined (⟨1,⟨1,map_one ρ⟩⟩ : Set.range ρ) u →
    ∃ g, Joined (1:G) g ∧ ρ g = u.val

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] [CompactSpace G] in
theorem paths_of_sector {I : Type*} (sector : V → I) (reach : SourceNode.A11 ρ S sector)
    (lift : LiftPaths ρ) : PurePaths ρ S := by
  intro x hx y hy
  obtain ⟨u,hu,eq⟩ := reach.reach x hx y hy
  obtain ⟨g,hg,eg⟩ := lift u hu
  exact ⟨g,hg,by rw [eg]; exact eq⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem compact_controls (closed : SourceNode.A10 ρ)
    (bounded : Bornology.IsBounded (Set.range ρ)) : IsCompact (Set.range ρ) :=
  Metric.isCompact_of_isClosed_isBounded closed bounded

end Project

section SourceProof
open FromAxioms.Laboratory FromAxioms.Symmetries FromAxioms.BitCoords
open FromAxioms.PairTables FromAxioms.Reconstruction
variable (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  {I : Type*} (sector : V → I) (reach : SourceNode.A11 ρ S sector)
  (lift : LiftPaths ρ)
  (D : Dynamics L) (a12 : SourceNode.A12 (observed D 2))
  (cal : Calibrated T L C) (rem : TestExtension.Subspaces (observed D))
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 (chart_mix C) cont stable
  (paths_of_sector sector reach lift)
  (BinaryDiscrimination.sure_yes D C a12 cal rem)
  (positive_of_approximation T L C D a12.approx cal) faces same action locality

/-- Alternative for an independently chosen chart and a control group
with a supplied path lift. The measured route below needs neither. -/
theorem quantum_theory_of_lift
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K → MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : SourceNode.A13 (M₀).tables (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed (observed D) N :=
  TestExtension.reconstruct (observed D) M₀ rem (fun N _ => ⟨(L.tests N).weight,rfl⟩)
    extend paths wire idle

end SourceProof
end
end FromAxioms.Reconstruction

namespace FromAxioms.Reconstruction
noncomputable section
open StateCount Laboratory PairTables QubitFromModel ThreeDimensions
open PairFromModel QuantumTheory ManyTables SourceNode
open scoped Matrix.Norms.Elementwise

universe u

/-- In a nontrivial measured bit family the new A12 starts the readout.
Only the normalized A6 records and the omission axioms are needed beyond
the measurements here. No geometry or reversible controls are used. -/
theorem Measurements.proper_level_faces {F : ℕ → System} (m : Measurements F)
    (a12 : A12 (observed m.D 2)) (outcomes : JointOutcomes.Available m.D)
    (rem : TestExtension.Subspaces (observed m.D)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ (observed m.D (k+1)).effects, ∃ j,
      A15 (observed m.D k) (observed m.D (k+1)) p j ∧
      ∃ x ∈ (observed m.D (k+1)).states, p x = 1 :=
  CompleteReadouts.witnessed _ rem (m.bit a12)
    (JointOutcomes.append m.D outcomes _) k hk

/-- Laboratory data before any dimension count. The bit, its chart and
its complete readout are built from the same finite experiment. -/
structure Apparatus (F : ℕ → System) (I G H : Type*) [Group G] [Group H] where
  m : Measurements.{u} F
  ρ : G →* (m.Space →L[ℝ] m.Space)
  stable : ∀ g, ρ g '' m.reduction.states ⊆ m.reduction.states
  a10 : A10 ρ
  label : m.Space → I
  a11 : A11 ρ m.reduction.states label
  a12 : A12 (observed m.D 2)
  rem : TestExtension.Subspaces (observed m.D)
  outcomes : JointOutcomes.Available m.D
  action : PairAction m.reduction.chart (Laboratory.pair m.L) H
  first : LocalTableActions.First (tables m.L) (observed m.D)
  right : LocalTableActions.RightIdle (tables m.L) (observed m.D)
  bitControl : ∀ g, liftChange m.reduction.chart m.reduction.shape.2 ρ g ∈ (observed m.D 2).changes
  physical : PairOperators.Realizes m.D m.reduction.chart action
  restrict : PairOmissions.RestrictsTwice (observed m.D)
  a3 : ∀ n, 1 ≤ n → A3 (observed m.D (size n))
  idle : A13 (tables m.L) (observed m.D)

variable {F : ℕ → System} {I G H : Type*} [Group G] [Group H]

namespace Apparatus
variable (s : Apparatus F I G H)

theorem append : CompleteReadouts.Append (observed s.m.D) (s.m.bit s.a12) :=
  JointOutcomes.append s.m.D s.outcomes _

def joint := JointOutcomes.pair s.m.D s.outcomes (s.m.bit s.a12)

theorem comparePair : PairRecords.Matches s.m.D (s.m.bit s.a12) s.joint :=
  JointOutcomes.pair_matches s.m.D s.outcomes _

theorem yes : BitAxioms.SureYesIsUnique s.m.reduction.states :=
  BinaryDiscrimination.sure_yes s.m.D s.m.reduction.chart s.a12 s.m.calibrated s.rem

/-- A11 fixes the sector of the measured pure bit states. -/
theorem single : OneSector s.m.reduction.states s.label :=
  s.a11.common

theorem locality : LocalChanges s.m.reduction.chart (Laboratory.pair s.m.L)
    s.m.reduction.shape.2 s.action s.ρ :=
  PairOperators.locality s.m.D _ _ s.action s.first s.right s.bitControl s.physical

theorem normalized_pair : (observed s.m.D 4).states =
    PairTables.normalized s.m.reduction.chart (Laboratory.pair s.m.L) := by
  have h := CalibratedPair.total s.m.D _ s.joint s.m.reduction.chart s.m.calibrated
    (PairRecords.products s.m.D _ s.joint s.comparePair)
  change {x ∈ (F 4).cone | (s.m.L.tests 4).total x = 1} = _
  rw [h]
  rfl

def model :=
  ObservableReconstruction.model s.ρ s.m.reduction.chart s.m.reduction.shape s.stable
    s.action s.label s.a11 s.m.D s.a12 s.m.calibrated
    (CompleteReadouts.faces s.m.D s.rem (s.m.bit s.a12) s.append)
    (Classical.choose (CalibratedPair.pair_face s.m.D _ s.joint s.m.reduction.chart
      s.m.calibrated s.rem (PairRecords.products s.m.D _ s.joint s.comparePair)))
    s.locality s.yes

/-- The pole is the first measured outcome in the very same readout. -/
theorem measured : homog s.m.reduction.chart s.model.shared.test =
    (s.m.bit s.a12).p 0 :=
  (Classical.choose_spec (CalibratedPair.pair_face s.m.D _ s.joint s.m.reduction.chart
    s.m.calibrated s.rem (PairRecords.products s.m.D _ s.joint s.comparePair))).2.2

theorem extend (K : s.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates s.model K) :
    SwapCnot.Extends (s.model.states K) (linearMaps (s.model.changes K)) :=
  PairOmissions.extension s.m.D _ s.joint s.m.reduction.chart s.m.calibrated
    s.model.shared s.measured K hk.ball hk.pole_eq s.rem s.restrict s.comparePair
    (PairOperators.presentation s.m.D _ _ s.action K s.physical s.normalized_pair
      (fun g => funext (PairOperators.evaluation s.model hk g)))

end Apparatus

/-- The pair controls and recorded register experiments use the model
just constructed, including the actual measured axes. -/
structure Experiments (F : ℕ → System) (I G H : Type*) [Group G] [Group H]
    extends Apparatus.{u} F I G H where
  pairLabel : (m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) → Pair 2 → I
  pairA11 : ∀ K, Coordinates toApparatus.model K →
    A11 (PairOperators.linear (toApparatus.model.changes K))
      (toApparatus.model.states K) (pairLabel K)
  ports : ∀ K : m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates toApparatus.model K →
    ∀ J, PairGates.Orientation J → ⇑J '' toApparatus.model.states K = TwoBits.qubitPairs →
      MeasuredRegisters.Ports m.D (SiteAxes.sites m.reduction.chart m.reduction.shape.2 K J)
        (toApparatus.model.changes K) J

variable (E : Experiments F I G H)

theorem Experiments.paths (K : E.m.Space ≃ᵃ[ℝ] (Coord 2 → ℝ)) (hk : Coordinates E.model K) :
    QuantumLinks.PairPaths (E.model.states K) (E.model.changes K) :=
  PairOperators.paths E.model hk (E.pairLabel K) (E.pairA11 K hk)

/-- Exact tests and their compact set of readings are conclusions at
every positive level, including the bit itself. -/
theorem reconstructed_readings :
    Module.finrank ℝ E.m.Space = 3 ∧ ∀ N, 1 ≤ N →
      Reconstructed (observed E.m.D) N ∧ TestLimits (observed E.m.D N) ∧
      BitTestLimits.ClosedTests (observed E.m.D N) ∧ measurement_mixtures (observed E.m.D N) ∧
      IsCompact (LaboratoryCalibration.readings (observed E.m.D N) '' (observed E.m.D N).effects) := by
  refine ReadoutReconstruction.all_levels E.m.D E.ρ E.m.reduction.chart E.m.reduction.shape
    E.stable E.action E.label E.a11 E.a12 E.m.calibrated E.rem
    (E.m.bit E.a12) E.append E.joint
    (PairRecords.products E.m.D _ E.joint E.comparePair)
    E.locality E.a10 E.a3 E.extend E.paths ?_ E.idle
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
end FromAxioms.Reconstruction
