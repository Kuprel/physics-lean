import FromAxioms.EnergyCoupling
import FromAxioms.ScalarControls
import FromAxioms.ProbeModels

/-!
# Three experiments with one original binary effect

This version takes the laboratory hypotheses with exact bit tests.
Use the same effect for the two charge probes, spacelike interference,
and the spin-two tests of the static response. The input comparisons,
spacelike probabilities, energy tests, ground state and long-range
source are treated separately in the proofs using A19 to A26.
Additional source, field, collision and apparatus data remain visible.
-/
namespace FromAxioms.AxiomExperiments
open MeasureTheory LaboratoryLimit LaboratoryCluster LocalVacuum WindowTests
  FiniteHistoryTests PulseStatistics LorentzSpectrum ModelOperations LabInterference
  QubitFromModel QuantumConsequences QuantumTheory TransitionMeter
  Charges ChargeTests ProbeModels VacuumCurvature FiniteGap
noncomputable section

section Predictions
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (D : Port O) (d : Meter O)

def chargeLaw :=
  (∀ m, passes d (copies m standard)) ∧
  ∀ m : ℕ, 0 < m → ∀ q r, passes d (copies m (family q r)) ↔
    Consistent (family q r) ∧ q = 2/3 ∧ r = -1

theorem anomaly : chargeLaw d := by
  refine ⟨construct d,fun m hm q r => ?_⟩
  rw [passes,SoftDetector.gauge_anomaly_cancellation d hm,charges_forced,and_self]

/-- A smooth minimum gives the mass and gap. One pole and frame
comparisons propagate the massless response across the connected
species. The massive modes satisfy the five-sector error estimate. -/
def actionLaw :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ), ContDiff ℝ 2 V → vacuum V → ∃ hv : Stable (mass V),
      Response (mass V) hv ∧
      (∀ (ι : Type) (energy : ι → ℝ) (source : ι → E) (meet : ι → ι → Prop),
        (∀ i, 0 < energy i) → (∀ i j, Relation.EqvGen meet i j) →
        EnergyCoupling.comparisons (mass V) hv d energy source meet →
        (∃ i, pole (mass V) (source i)) →
        EnergyCoupling.universalEnergy (mass V) hv energy source) ∧
      ∀ (ι : Type) [Fintype ι] (R : MassiveExpansion.Sources ι (Massive (mass V)))
          (m : ℕ), 0 < m → ∀ q r, passes d (copies m (family q r)) →
        (∀ i, MassiveExpansion.allowed q r (R.vertex i)) →
        MassiveExpansion.law (FiniteGap.sector (mass V) hv) R

theorem action : actionLaw d := by
  intro E _ _ _ V smooth s3
  have hv := VacuumCurvature.stable V smooth s3
  refine ⟨hv,response _ hv,fun _ e s meet => EnergyCoupling.coupling _ hv d e s meet,?_⟩
  intro ι _ R m hm q r test ok
  exact MassiveExpansion.leading_gravity_matter_action d _ hv R hm
    ((SoftDetector.compatible _ _ _).mp test.1) ((SoftDetector.compatible _ _ _).mp test.2) ok

def shared :=
  ∃ d : Meter O, d.test = D.yes ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, ∃ x ∈ O.states, d.test x = p) ∧
    chargeLaw d ∧ actionLaw d

theorem with_port : shared D := by
  obtain ⟨d,eq⟩ := ObservedTests.same_effect D
  exact ⟨d,eq,by rw [eq]; exact ObservedTests.calibration D,anomaly d,action d⟩

end Predictions

section Histories
variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
  (rules : Rules M ops)

def predictions :=
  (∃ D : Port (ops 2), shared D) ∧
  ∀ (A ι F : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
      [AddCommGroup F] [Module ℂ F] (B : Histories A ι F) (P : Samples ops A),
    generated A → HistorySpectrum.compose B → uniform rules P B →
    run B rules P (1,0) → run B rules P (0,1) →
    (∃ s : State A, approximable rules P s) ∧
    ∃ D : Port (ops 2), shared D ∧ ∀ (s : State A) (hs : approximable rules P s),
      ∃ T : Translates s B, ∀ (n : ℕ) (Q : Probes B rules P n),
        (∀ i x, 0 < x → Measure.map (change x) ((components Q s hs).packets i).μ =
          ENNReal.ofReal (x^(Q.up i)/x^(Q.down i)) • ((components Q s hs).packets i).μ) ∧
        ((∀ i, Q.adj (Q.adj i) = i) →
        (∀ i, Q.up (Q.adj i) = Q.up i) → (∀ i, Q.down (Q.adj i) = Q.down i) →
        (∃ i v, 0 < (s.mean (star (B.source i v) * B.source i v)).re ∧
          Nonempty (SpacetimeFields.Tests (field Q s hs T) i)) →
        ∀ U : Controls (field Q s hs T), no_disturbance (field Q s hs T) U D →
          ∀ i j f g, B.sep f g →
            (Even n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              LocalVacuum.X s B j g * LocalVacuum.X s B i f) ∧
            (Odd n → LocalVacuum.X s B i f * LocalVacuum.X s B j g =
              -(LocalVacuum.X s B j g * LocalVacuum.X s B i f)))

theorem from_rules : predictions rules := by
  obtain ⟨D⟩ := exists_port rules
  refine ⟨⟨D,with_port D⟩,?_⟩
  intro A ι F _ _ _ _ _ _ B P h hc hu h₁ h₂
  obtain ⟨ha,d,hd⟩ := WindowTests.general_spin_statistics B rules P h hc hu h₁ h₂
  exact ⟨ha,d,with_port d,hd⟩

end Histories

section Operational
open StateCount ThreeDimensions Turns TwoBits PairTables PairFromModel ManyTables OperationalRegisters
  Laboratory BitCoords Symmetries Reconstruction

variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (h1 : FiniteShape S) (mix : Convex ℝ S)
  (cont : ∀ v, Continuous fun g => ρ g v) (stable : ∀ g, ρ g '' S ⊆ S)
  (h4 : PurePaths ρ S) (h5 : Laboratory.ExactBitTests L C) (one : Single L C)
  (faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1)))
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) h1.2 action ρ)

local notation "M₀" => counted L C h1 mix cont stable h4 h5 one faces same action locality

/-- Use the original odds and states with the reconstruction hypotheses,
including the exact bit tests and idle extension. -/
theorem from_axioms (D : Dynamics L) (h3 : TestExtension.Subspaces (observed D))
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : SourceNode.A13 (M₀).tables (observed D)) :
    predictions (show Rules M₀ (observed D) from ⟨h3,fun N _ => ⟨(L.tests N).weight,rfl⟩,idle,extend,paths,wire⟩) :=
  from_rules _

end Operational

open QuantumSystems MatrixLabs Reconstruction ScalarLaboratory
open ScalarControls (controls matrixRules)

/-- The concrete laboratory and the nonzero spin-zero tests use
one readout. The other predictions retain their stated field inputs. -/
theorem concrete :
    ∃ (P : Samples (observed dynamics) ℂ) (D : Port (observed dynamics 2)) (s : State ℂ)
      (hs : approximable matrixRules P s) (T : Translates s histories),
    shared D ∧ (0 < (s.mean (star (source first) * source first)).re) ∧
    Nonempty (SpacetimeFields.Tests (field (probes matrixRules P) s hs T) ()) ∧
    no_disturbance (field (probes matrixRules P) s hs T) (controls s hs T) D ∧
    ∀ i j f g, histories.sep f g →
      X s histories i f * X s histories j g = X s histories j g * X s histories i f := by
  obtain ⟨P,D,s,hs,T,ha,ht,hu,h⟩ := ScalarControls.concrete
  exact ⟨P,D,s,hs,T,with_port D,ha,ht,hu,h⟩

end
end FromAxioms.AxiomExperiments
