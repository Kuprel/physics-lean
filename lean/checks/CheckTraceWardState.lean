import checks.CheckGapSampling
import checks.CheckTraceSuppression

/-!
# Every missing energy of the density field is absent from its point limit

The smoothed vector may contain the vacuum. The proof uses the same
spectral projections before and after shrinking the probes.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable {m : ℝ} {v : T.H.carrier}

theorem energy_vectors (P : Phases T) (e : Charge.excludes T m) (i : ℕ) :
    energyLaw T ((energy P).vectors i) (Ioo 0 m) = 0 := by
  let x := (energy P).state (complexify (TraceHeat.probe 0 i))
  have g : energyLaw T x (Ioo 0 m) = 0 := by
    unfold x Insertion.state
    rw [Charge.energy_label]
    exact e _
  have a : Measurable time := (spectrum T).measurable
  rw [energyLaw,Measure.map_apply a measurableSet_Ioo] at g ⊢
  change (spectrum T).diag ((valid T).apply halfStep x) _ = 0
  rw [(valid T).law]
  exact withDensity_absolutelyContinuous _ _ g

theorem energy_point (h : T.Reconstructed) (P : Phases T) (e : Charge.excludes T m)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) :
    (jointData h v).pairs (Prod.snd ⁻¹' Ioo 0 m) = 0 := by
  rw [JointShell.Data.pairs,Measure.map_apply
    ((jointData h v).mass_meas.prodMk (jointData h v).energy) (measurable_snd measurableSet_Ioo)]
  have a : Measurable time := (spectrum T).measurable
  change T.theory.energyMomentum.diagonal v (time ⁻¹' Ioo 0 m) = 0
  rw [← Measure.map_apply a measurableSet_Ioo]
  apply (energyLaw_null_iff measurableSet_Ioo _).mpr
  let J := T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 m)
  exact tendsto_nhds_unique ((J.continuous.tendsto v).comp u) (tendsto_const_nhds.congr
    fun i => ((energyLaw_null_iff measurableSet_Ioo _).mp (energy_vectors P e i)).symm)

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem conserved_state (P : Phases M.hierarchy) {v : M.hierarchy.H.carrier}
    (f : Tendsto (energy P).vectors atTop (𝓝 v)) (L : ℝ) :
    ∃ w : M.hierarchy.H.carrier, JointShell.WardBalance (jointData M.properties.1 (point M))
      (jointData M.properties.1 v) (jointData M.properties.1 w) L := by
  obtain ⟨W⟩ := M.refinement.continuum.ward
  have h := M.properties.1
  have b := M.refinement.continuum.trace
  have a := M.refinement.continuum.fieldSpace
  have d (t : ℝ) (p : 0 < t) (x : Space) :
      traced M.hierarchy t x = WardRadial.read (jointData h (point M)) t x := by
    rw [WardRadial.read_eq,point_reads M t p x]
    exact trace_value h b a W P p x
  obtain ⟨w,j⟩ := (combined P (L^2)).limit h P
  refine ⟨w,(conserved h b a W).law.balance d ?_⟩
  intro t p x
  rw [← d t p x]
  exact physical_square h b a W P f j p x

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.energy_vectors
#print axioms WilsonPublicCheck.Trace.energy_point
#print axioms WilsonPublicCheck.Trace.conserved_state
