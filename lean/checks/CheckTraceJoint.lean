import checks.CheckTraceOscillation
import checks.CheckTraceSpatial

/-!
# The physical joint transform of a point trace vector

The left side uses the same Hamiltonian and momentum projections as the
vacuum sector. The right side uses the radial connected trace. Positive
smoothing by a half unit at each end accounts for the shift by one.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Sparse TraceHeat

theorem sample_point (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    {v : T.H.carrier} (w : Tendsto (sharpStates T) atTop (𝓝 v))
    {r : ℝ} (a : 0 ≤ r) (z : Spacetime) :
    2 * kernel P (1+r) (0,0) - 2 * sampleState T v r z =
    kernel P (1+r) (0,0) - kernel P (1+r) (0,z) -
      kernel P (1+r) (z,0) + kernel P (1+r) (z,z) := by
  have k := (zero_data h b P).regular (1+r) (by positivity)
  have u := sharp k 0 0
  have l := (u.const_mul 2).sub ((((sampling T a z).tendsto v).comp w).const_mul 2)
  have q := ((u.sub (sharp k 0 z)).sub (sharp k z 0)).add (sharp k z z)
  refine tendsto_nhds_unique l (q.congr fun i => ?_)
  exact (k.diff (probe 0 i) (probe z i)).symm.trans (sample_diff h b P a i z).symm

theorem site_origin : site 0 0 = 0 := by
  apply PiLp.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact site_time _ _
  | cast j => exact congrArg (fun v : Space => v j) (site_space 0 0)

theorem site_inner (p : Spacetime) (x : Space) :
    ⟪p,site x 0⟫_ℝ = ⟪spatial p,x⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_castSucc]
  simp [spatial,site]
  exact Or.inl (site_time x 0)

theorem joint_sample (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    (a : TableLaws T) (W : T.StressWardLaws)
    {v : T.H.carrier} (w : Tendsto (sharpStates T) atTop (𝓝 v))
    {r : ℝ} (q : 0 ≤ r) (x : Space) :
    sampleState T v r (site x 0) = (T.traceTwo (Real.sqrt ((1+r)^2+‖x‖^2))).re := by
  have e := sample_point h b P w q (site x 0)
  have j := radial_kernel h b a W P (show 0 < 1+r by positivity)
  have o := j 0 0
  have s := j x 0
  have t := j 0 x
  have u := j x x
  simp only [site_origin,sub_self,zero_sub,norm_neg,sub_zero] at o s t u
  rw [o,t,s,u] at e
  linarith only [e]

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem physical_vector : ∃ v : M.hierarchy.H.carrier,
    Tendsto (sharpStates M.hierarchy) atTop (𝓝 v) ∧
    ∀ r : ℝ, 0 ≤ r → ∀ x : Space,
      (∫ p, Real.exp (-r * time p) * Real.cos ⟪spatial p,x⟫_ℝ
        ∂M.hierarchy.theory.energyMomentum.diagonal v) =
      M.tracePair (Real.sqrt ((1+r)^2+‖x‖^2)) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  obtain ⟨W⟩ := M.refinement.continuum.ward
  have h := M.properties.1
  have b := M.refinement.continuum.trace
  obtain ⟨v,w⟩ := point_limit h b P
  refine ⟨v,w,fun r q x => ?_⟩
  refine Eq.trans ?_ (joint_sample h b P M.refinement.continuum.fieldSpace W w q x)
  apply integral_congr_ae
  filter_upwards [cone_ae h v] with p hp
  rw [oscillation,site_inner,attenuation,max_eq_right ((norm_nonneg (spatial p)).trans hp),mul_comm]

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.sample_point
#print axioms WilsonPublicCheck.Trace.site_origin
#print axioms WilsonPublicCheck.Trace.site_inner
#print axioms WilsonPublicCheck.Trace.joint_sample
#print axioms WilsonPublicCheck.Trace.physical_vector
