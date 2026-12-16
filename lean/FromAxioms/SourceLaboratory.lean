import FromAxioms.ControlImage
import FromAxioms.SingleLevel
import FromAxioms.WeightedFaces
import FromAxioms.SharedSources

/-!
# Reconstruction and the three experimental conclusions

Use only the actual operator image of the controls. The original
labels need not be compact or even topological. One-sector reachability,
test closure, weight calibration and the pair and register model remain
explicit. The subspace assumption uses A15 through A18. Wiring uses
A3, A6 and A14 on the same registers as the idle extensions in A13.
-/
namespace FromAxioms.SourceLaboratory
open ModelOperations SourceNode StateCount ThreeDimensions TwoBits Turns
  QubitFromModel QuantumTheory QuantumConsequences PairTables PairFromModel
  ManyTables OperationalRegisters Laboratory Symmetries Reconstruction
  CausalPulses LaboratoryLimit LocalVacuum LaboratoryCluster HistoryOrbits
noncomputable section

section Physical
variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {F : ℕ → System} {M : Model ρ S F H} {ops : Family F}
  (r : Rules M ops)

def physical :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Generator Protocol Event Pair Screen Link : Type)
    (prob : Frame X → Protocol → Event → ℝ) (spectrum : Generator → Set ℝ)
    (g : Generator) (T : StaticTest Pair Screen) (src dst : Link → ObserverAction.Event X),
    A19 prob → A20 (elapsed src dst) → ∀ a22 : A22 spectrum,
    A23 T → A24 T → A25 T → A26 T →
    ∀ (A ι F : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
      [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
      (P : Samples ops A) (ref : ℝ) (loc : F → Set (ObserverAction.Event X)),
      generated A → HistorySpectrum.compose B → uniform r P B →
      measured (fun p => p.1.1) spectrum g ref B r P (1,0) →
      measured (fun p => p.1.2) spectrum g ref B r P (0,1) →
      SharedSources.joint prob spectrum a22 g T B r P ref src dst loc

end Physical

section Operational
variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [Group H]
  {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (T : Laboratory.Tomography F) (L : Labs T) (C : WeightedChart (F 2) S)
  (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S) (a10 : A10 ρ)
  {I : Type*} (sector : V → I) (a11 : A11 ρ S sector)
  (single : OneSector S sector) (D : Dynamics L) (a12 : A12 (observed D 2))
  (closure : TestLimits (observed D 2)) (cal : Calibrated T L C)
  (rem : TestExtension.Subspaces (observed D))
  (capacity : WeightedFaces.readouts T L D)
  (same : PairFaceIsBit C (Laboratory.pair L)) (action : PairAction C (Laboratory.pair L) H)
  (locality : LocalChanges C (Laboratory.pair L) shape.2 action ρ)

local notation (name := sourceLabModel) "M₀" => counted L C shape (chart_mix C)
  (ControlImage.continuous_apply ρ) (ControlImage.preserves ρ stable)
  (ControlImage.paths ρ sector a11 single) (exact_of_limits T L C D a12 closure cal)
  (SingleLevel.single T L D C (SingleLevel.omitted T L D rem) cal)
  (WeightedFaces.hierarchy T L D capacity rem) same action (ControlImage.pair ρ locality)

/-- The same reconstructed laboratories supply the detector and the history
samples. Each prediction applies when the corresponding physical tests
are realized. Complete readouts supply the proper level faces via A15. -/
theorem from_sources
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      SwapCnot.Extends ((M₀).states K) (linearMaps ((M₀).changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      QuantumLinks.PairPaths ((M₀).states K) ((M₀).changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M₀ K →
      MeasurementMixtures.Wiring M₀ (observed D) K)
    (idle : A13 (M₀).tables (observed D)) :
    let _ := ControlImage.compact ρ shape stable a10
    Module.finrank ℝ V = 3 ∧ (∀ N, 1 ≤ N → Reconstructed (observed D) N) ∧
      ∃ r : Rules M₀ (observed D), physical r := by
  let _ := ControlImage.compact ρ shape stable a10
  have rules : Rules M₀ (observed D) :=
    ⟨rem,fun n _ => ⟨(L.tests n).weight,rfl⟩,idle,extend,paths,wire⟩
  obtain ⟨dim,models⟩ := TestExtension.reconstruct (observed D) M₀
    rem rules.base extend paths wire idle
  refine ⟨dim,models,rules,?_⟩
  intro X _ _ _ _ _ _ _ _ prob spectrum g test src dst a19 a20 a22 a23 a24 a25 a26
    A ι Field _ _ _ _ _ _ B P ref loc
  exact SharedSources.predictions prob a19 spectrum a22 g test a23 a24 a25 a26
    B rules P ref src dst a20 loc
    (Reconstruction.preparations (L.tests 2).weight _ rfl) a12

end Operational
end
end FromAxioms.SourceLaboratory
