import checks.CheckTraceMassState
import checks.CheckBoostScalar

/-!
# A physical projection criterion for the lightest scalar

The projected vector is an eigenvector of invariant mass in the sense
of joint spectral support. Its energy need not be sharp. The adjacent
interval tests only the trace component in this same Hilbert space.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem point_ne_zero : point M ≠ 0 := by
  intro v
  have q : mass M = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    apply (projection_zero M MeasurableSet.univ).mp
    rw [component,v,map_zero]
  have r := M.trace_short
  have z : Tendsto (fun t => t^8 * (Real.log t⁻¹)^2 * M.tracePair t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t p
    rw [(mass_law M).value _ p,q,integral_zero_measure,mul_zero]
  exact r.1.ne (tendsto_nhds_unique z r.2)

theorem particle {m : ℝ} : component M {m} ≠ 0 ↔ 0 < mass M {m} := by
  rw [ne_eq,projection_zero M (measurableSet_singleton _)]
  exact pos_iff_ne_zero.symm

theorem atom_finite (m : ℝ) : mass M {m} ≠ ⊤ :=
  ne_top_of_le_ne_top ((mass_reading M).finite_below m)
    (measure_mono (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)))

theorem at_threshold (η : ℝ) :
    MassLaplace.isolated (mass M) (Motion.threshold M) η ↔
    component M {Motion.threshold M} ≠ 0 ∧
      component M (Ioo (Motion.threshold M) (Motion.threshold M + η)) = 0 := by
  rw [MassLaplace.isolated,particle,projection_zero M measurableSet_Ioo]
  exact ⟨fun a => ⟨a.1,a.2.2.2⟩,fun a => ⟨a.1,atom_finite M _,Motion.mass_bound M,a.2⟩⟩

theorem particle_criterion :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) mass ↔
      ∃ N : MatchedModel G, 0 < Motion.threshold N ∧
        component N {Motion.threshold N} ≠ 0 ∧
        ∃ η : ℝ, 0 < η ∧ component N (Ioo (Motion.threshold N) (Motion.threshold N + η)) = 0 := by
  constructor
  · rintro ⟨N,m,η,_,p,_,_,e,h,_,_,j⟩
    obtain ⟨q,rfl⟩ := (Motion.least_iff N).mp e
    exact ⟨N,q,(particle N).mpr h,η,p,(projection_zero N measurableSet_Ioo).mpr j⟩
  rintro ⟨N,q,h,η,p,j⟩
  obtain ⟨_,_,_,_,_,z,b,_⟩ := N.properties
  exact ⟨N,Motion.threshold N,η,q,p,z,b,(Motion.least_iff N).mpr ⟨q,rfl⟩,
    (particle N).mp h,atom_finite N _,Motion.mass_bound N,(projection_zero N measurableSet_Ioo).mp j⟩

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.point_ne_zero
#print axioms WilsonPublicCheck.Trace.particle
#print axioms WilsonPublicCheck.Trace.atom_finite
#print axioms WilsonPublicCheck.Trace.at_threshold
#print axioms WilsonPublicCheck.Trace.particle_criterion
