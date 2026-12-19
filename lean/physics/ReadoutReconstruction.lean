import physics.ObservableReconstruction
import physics.RegisterProbes
import physics.EffectReadings
import physics.CalibratedPair
import physics.SectorReadings

open Theory.OperationalProperties

/-!
# Recovering test limits from the reconstructed registers

The two clauses of BitCompleteness give exact discrimination for bit geometry
and approximation for the necessary inequalities on
joint probabilities. They suffice to construct the model before any claim
about exact availability of arbitrary effects. The larger registers then
supply those effects by readout, reversible control and restriction.
Use the same initial bit readout in the count and the agreement face.
Only a finite list of product inputs is calibrated at each width.
-/
namespace Theory.ReadoutReconstruction
noncomputable section
open StateCount Laboratory Reconstruction PairTables ObservableControls
open Symmetries QubitFromModel ThreeDimensions PairFromModel QuantumTheory
open ManyTables ManyBitPauli Axioms

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T} (D : Dynamics L)

/-- Measured product probabilities in the chosen port convention.
One recorded list per width allows every binary grouping by A3. -/
def Records (b : Sites F) (G : Changes) (J : PairWigner.Chart) : Prop :=
  IdlePlacement.PairAccess (tables L) (observed D) b G J ∧
  ∃ C : ∀ n, (F (size n)).Space →ₗ[ℝ] Register (n+1),
    (∀ n, 1 ≤ n → A3 (observed D (size n)) (C n)) ∧
    (∀ n, 1 ≤ n → ∀ i, RegisterProbes.basis (tables L) b n i ∈ (observed D (size n)).states) ∧
    (∀ n, 1 ≤ n → ∀ i j, (C n (RegisterProbes.basis (tables L) b n i) j j).re =
      (matrix (tables L) b n (RegisterProbes.basis (tables L) b n i) j j).re)

variable {V G H I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [Group H] {S : Set V}
  (ρ : G →* (V →L[ℝ] V)) (C : WeightedChart (F 2) S)
  (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S)
  (A : PairAction C (Laboratory.pair L) H)
  (label : V → I) (a11 : PureTransport ρ S)
  (a6 : BitCompleteness (observed D 2)) (cal : UnitOnBase (L.tests 2).weight C)
  (rem : TestExtension.Subspaces (observed D))
  (bit : CompleteReadouts.Complete (observed D 2) 2)
  (append : CompleteReadouts.Append (observed D) bit)
  (joint : CompleteReadouts.Joint bit bit (observed D 4))
  (product : CalibratedPair.Products D bit joint.toCoupling)
  (locality : LocalChanges C (Laboratory.pair L) shape.2 A ρ)

include shape a6 cal rem in
/-- An alternative criterion for the sector conclusion using only local
test resolution and two pure preparations with a common label. -/
theorem one_sector (read : SectorReadings.Resolved S label)
    {a b : V} (ha : a ∈ S.extremePoints ℝ) (hb : b ∈ S.extremePoints ℝ)
    (ne : a ≠ b) (eq : label a = label b) : ConstantLabel (S.extremePoints ℝ) label :=
  SectorReadings.from_pair label shape (convex_of_image (A := F 2) C.coords C.image)
    (BinaryDiscrimination.sure_yes D C a6 cal (BinarySubspaces.of_subspaces _ rem)) read ha hb ne eq

local notation "M₀" => ObservableReconstruction.model ρ C shape stable A a11 D
  a6 cal (CompleteReadouts.faces D (TestExtension.faces _ rem) bit append)
  (Classical.choose (CalibratedPair.pair_face D bit joint C cal (TestExtension.faces _ rem) product))
  locality (BinaryDiscrimination.sure_yes D C a6 cal (BinarySubspaces.of_subspaces _ rem))

/-- The test-limit conclusion holds at every positive size, including
the bit. All operational hypotheses refer to the original observations. -/
theorem all_levels (a10 : ClosedControls ρ)
    (a2 : ∀ n, 1 ≤ n → A2 (observed D (size n)))
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (records : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      ∀ J, PairGates.Orientation J → ⇑J '' (M₀).states K = TwoBits.qubitPairs →
        Records D (SiteAxes.sites C shape.2 K J) ((M₀).changes K) J)
    (idle : AppendIdle (tables L) (observed D)) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N →
      Reconstructed (observed D) N ∧ UniformClosure (observed D N).states (observed D N).effects ∧
      BitTestLimits.ClosedTests (observed D N) ∧ measurement_mixtures (observed D N) ∧
      IsCompact (LaboratoryCalibration.readings (observed D N) '' (observed D N).effects) := by
  let _ := ObservableControls.compact ρ (ObservableReconstruction.invariant ρ stable) shape a10
  let _ := topological_group ρ (ObservableReconstruction.invariant ρ stable) shape
  have base (N : ℕ) (_ : 1 ≤ N) :
      ∃ w : Apart.Weight (F N), (observed D N).states = Apart.base w :=
    ⟨(L.tests N).weight,rfl⟩
  have wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      MeasurementMixtures.Wiring M₀ (observed D) K := by
    intro K hk J ho hj
    obtain ⟨pairAccess,R,a3,prepared,agree⟩ := records K hk J ho hj
    exact RegisterProbes.equipment D (tables L) _ _ J R prepared agree a2 a3 pairAccess
  obtain ⟨dim,reconstructed⟩ :=
    TestExtension.reconstruct (observed D) M₀ rem base extend paths wire idle
  refine ⟨dim,fun N hN => ?_⟩
  obtain ⟨_,_,complete⟩ := MeasurementMixtures.all_charts M₀ (observed D)
    (TestExtension.faces (observed D) rem) base extend paths wire N hN
  exact ⟨reconstructed N hN,fun e valid _ => complete e valid,
    fun e _ valid _ _ => complete e valid,EffectReadings.mixtures _ complete,
    EffectReadings.compact _ complete⟩

end
end Theory.ReadoutReconstruction
