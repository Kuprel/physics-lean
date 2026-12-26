import checks.CheckTraceTranslate

/-!
# A joint energy and momentum reading

After positive time smoothing the cosine reading is continuous in the
vector. A difference of equal probes determines it by polarization.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat PointSpectrum

def oscillation (r : ℝ) (z p : Spacetime) :=
  Real.cos ⟪p,z⟫_ℝ * attenuation r p

theorem oscillation_measurable (r : ℝ) (z : Spacetime) :
    Measurable (oscillation r z) := by
  unfold oscillation attenuation time
  fun_prop

theorem oscillation_bound {r : ℝ} (a : 0 ≤ r) (z p : Spacetime) :
    |oscillation r z p| ≤ 1 := by
  rw [oscillation,abs_mul,abs_of_nonneg (att_positive _ _)]
  exact (mul_le_of_le_one_left (att_positive _ _) (Real.abs_cos_le_one _)).trans (att_bound a _)

def sampleState (T : Hierarchy C) (v : T.H.carrier) (r : ℝ) (z : Spacetime) :=
  ∫ p, oscillation r z p ∂T.theory.energyMomentum.diagonal v

theorem sampling (T : Hierarchy C) {r : ℝ} (a : 0 ≤ r) (z : Spacetime) :
    Continuous fun v => sampleState T v r z :=
  (valid T).average (oscillation_measurable _ z) (oscillation_bound a z)

theorem split_sample (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {r : ℝ} (a : 0 ≤ r) (z : Spacetime) :
    ∫ p, factor z p * attenuation r p ∂μ =
    2 * (∫ p, attenuation r p ∂μ) - 2 * (∫ p, oscillation r z p ∂μ) := by
  have j : Integrable (oscillation r z) μ := (integrable_const (1:ℝ)).mono'
    (oscillation_measurable r z).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact oscillation_bound a _ _)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    ((att_integrable a μ).const_mul _) (j.const_mul _)]
  simp only [factor,oscillation,sub_mul,mul_assoc]

theorem sample_origin (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    {r : ℝ} (a : 0 ≤ r) (i : ℕ) :
    (∫ p, attenuation r p ∂T.theory.energyMomentum.diagonal (sharpStates T i)) =
    TraceHeat.reading (kernel P) (probe 0 i) (1+r) := by
  rw [smeared_law h b P _ (by positivity)]
  simpa only [sharpStates,smoothState,one_mul] using att_smooth h (state T (complexify (probe 0 i))) r (fun _ => 1)

theorem sample_diff (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T)
    {r : ℝ} (a : 0 ≤ r) (i : ℕ) (z : Spacetime) :
    2 * TraceHeat.reading (kernel P) (probe 0 i) (1+r) - 2 * sampleState T (sharpStates T i) r z =
    TraceHeat.reading (kernel P) (probe 0 i - probe z i) (1+r) := by
  rw [← sample_origin h b P a,sampleState,← split_sample _ a,
    smeared_law h b P _ (by positivity),state_sub,← state_translate h P z i,
    diagonal_difference h,factor_average]
  exact att_smooth h (state T (complexify (probe 0 i))) r (factor z)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.oscillation
#print axioms WilsonPublicCheck.Trace.oscillation_measurable
#print axioms WilsonPublicCheck.Trace.oscillation_bound
#print axioms WilsonPublicCheck.Trace.sampleState
#print axioms WilsonPublicCheck.Trace.sampling
#print axioms WilsonPublicCheck.Trace.split_sample
#print axioms WilsonPublicCheck.Trace.sample_origin
#print axioms WilsonPublicCheck.Trace.sample_diff
