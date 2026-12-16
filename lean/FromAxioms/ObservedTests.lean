import FromAxioms.LaboratoryCluster
import FromAxioms.FrameDetector
import FromAxioms.MatrixReconstruction

/-!
# One original test for the charge and spin experiments

Use the same two-level effect in both experiments. Every probability
from zero to one is attained by an original preparation. The two probe
comparisons use this effect, as do the two interference comparisons.
The reconstruction uses the laboratory and device hypotheses. The
matrix laboratory supplies a concrete instance of the device rules.
No availability of an external field source or local pulse is inferred
from availability of the detector.
-/
namespace FromAxioms.ObservedTests
open Matrix StateCount QubitFromModel QuantumTheory ModelOperations StateAutomorphisms
  QuantumConsequences KadisonWigner Universal TransitionMeter LabInterference
  FrameDetector Charges ChargeTests PremiseLinks
noncomputable section

section Binary
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Port O)

/-- Calibration includes a certain yes and a certain no. -/
theorem calibration (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ O.states, D.yes a = p := by
  let v : Fin 2 → ℂ := ![(Real.sqrt p : ℂ),(Real.sqrt (1-p) : ℂ)]
  have ha : (Real.sqrt p : ℂ) * Real.sqrt p = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp.1
  have hb : (Real.sqrt (1-p) : ℂ) * Real.sqrt (1-p) = ((1-p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp.2)
  have hv : star v ⬝ᵥ v = 1 := by
    simp only [v,dotProduct,Fin.sum_univ_two,Pi.star_apply,cons_val_zero,
      cons_val_one,Complex.star_def,Complex.conj_ofReal,ha,hb]
    push_cast
    ring
  obtain ⟨a,pa,he⟩ := D.chart.states.surjOn (ketbra_mem hv)
  refine ⟨a,pa,?_⟩
  rw [D.read _ pa,he]
  change (v 0 * star (v 0)).re = p
  simp only [v,cons_val_zero,Complex.star_def,Complex.conj_ofReal,ha,Complex.ofReal_re]

theorem same_effect : ∃ M : Meter O, M.test = D.yes := by
  choose a pa eq using fun z => D.chart.states.surjOn (ketbra_mem (normalized z))
  have odds_eq (z : ℂ) : D.yes (a z) = click z := by
    rw [D.read _ (pa z),eq z]
    have h := reading z
    rw [trace_mul_cycle,basisP_eq,Matrix.single_mul_single_same,one_mul,
      trace_single_mul,one_smul] at h
    exact h
  exact ⟨⟨a,D.yes,pa,D.available,odds_eq⟩,rfl⟩

/-- The same readout is calibrated and realizes both comparisons.
Neither probability equality is postulated for arbitrary preparations. -/
def available (O : Operations W) :=
  ∃ (D : Port O) (M : Meter O), M.test = D.yes ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, ∃ a ∈ O.states, M.test a = p) ∧
    (¬sameRun M (parallel Unit) (fun _ => 1)) ∧
    (∀ m : ℕ, 0 < m → ∀ q r : ℝ,
      (probe M (copies m (family q r)) 0 ∧ probe M (copies m (family q r)) 1) ↔
        Consistent (family q r)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (U V : E ≃ₗ[ℂ] E), preserves U → preserves V →
        independent D U V → NoSignal U V.toLinearMap)

theorem both (hp : Nonempty (Port O)) : available O := by
  obtain ⟨D⟩ := hp
  obtain ⟨M,eq⟩ := same_effect D
  refine ⟨D,M,eq,?_,single M,fun m hm q r => ?_,?_⟩
  · rw [eq]
    exact calibration D
  · exact (family_test M hm q r).trans (charges_forced q r).symm
  · intro E _ _ U V hu hv h
    exact no_signal D hu hv h

end Binary

section Operational
open ThreeDimensions Turns TwoBits PairTables PairFromModel ManyTables OperationalRegisters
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
    available (observed D 2) := by
  have r : Rules M₀ (observed D) := ⟨h3,fun N _ => ⟨(L.tests N).weight,rfl⟩,idle,extend,paths,wire⟩
  exact both (exists_port r)

end Operational

section Instance
open QuantumSystems QuantumCone QuantumOperations MatrixLabs Reconstruction BitCoords

/-- No external device assumptions are required for the matrix example. -/
theorem concrete : available (observed dynamics 2) := by
  refine from_axioms (ρ := rotate) tomography labs blochChart
    ⟨model.compact,model.inside⟩ model.convex rotate_cont rotate_stable rotate_paths
    all_bit_tests one_level (fun m _ => quantumFace m) shared action
    (local_changes model.inside) dynamics MatrixReconstruction.subspace ?_ ?_ ?_ ?_
  · exact fun _ hk => ChartDevices.extend hk
  · exact fun _ hk => ChartDevices.paths hk
  · rw [same_family]
    intro _ hk J ho hj
    have w := ChartDevices.wiring hk J ho hj
    exact ⟨w.states,w.read,fun n hn => (w.circuits n hn).before,w.pair⟩
  · rw [same_family]
    exact fun n _ => DeviceExample.idle n

end Instance
end
end FromAxioms.ObservedTests
