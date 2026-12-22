import math.MassProbe
import physics.MassAbel
import physics.UnsolvedTargets

/-!
# Quadratically smoothed counts of invariant mass

The compact energy test is a continuous function of z = exp(−tE)
after factoring out the damping. Its response gives a quadratic
cutoff in squared mass. The same identity works at every scale.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology MassProfile

variable {μ : Measure ℝ} {F : ℝ → ℝ} {c t a x : ℝ}

theorem inner_test (v : 0 ≤ x) (p : 0 < t) (b : 0 < c) :
    innerRead t x (testFn c) = area/t^2 * square c ((t*x)^2) := by
  rw [← shell_probe v p,innerRead,sample]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E _
  simp only [damp,shell,mul_assoc,neg_mul,read_test b]

theorem ref_test (a : ℝ) (b : 0 < c) :
    reference a (testFn c) = area * (a/23040*c^5) := by
  have eq (y : ℝ) :
      y^7 * exp (-y) * testFn c (damp 1 y) = y^7*probe c y := by
    rw [damp,neg_mul,one_mul,mul_assoc,read_test b]
  simp only [reference,sample,eq]
  rw [probe_moment b]
  ring

theorem Law.square_integrable (r : Law F μ) (p : 0 < t) (b : 0 < c) :
    Integrable (fun x => square c ((t*x)^2)) μ := by
  have y := area_pos
  have k : area/t^2 ≠ 0 := by positivity
  refine ((r.inner_integrable p (test_cont c)).const_mul ((area/t^2)⁻¹)).congr ?_
  filter_upwards [MassLaplace.supported.mp r.support] with x v
  rw [inner_test v p b,inv_mul_cancel_left₀ k]

theorem Law.average_test (r : Law F μ) (p : 0 < t) (b : 0 < c) :
    averaged μ t (testFn c) = area/t^2 * quadraticMoment μ t c := by
  rw [averaged,quadraticMoment,← integral_const_mul]
  exact integral_congr_ae ((MassLaplace.supported.mp r.support).mono fun _ v => inner_test v p b)

theorem smooth_count (r : Law F μ) (p : 0 < a) (h : short F a) (b : 0 < c) :
    Tendsto (fun t => factor t * quadraticMoment μ t c) (𝓝[>] 0) (𝓝 (a/23040*c^5)) := by
  have q := (energy_limit r p h (test_cont c)).div_const area
  rw [ref_test _ b,mul_div_cancel_left₀ _ area_pos.ne'] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t u
  have t₀ : 0 < t := u
  rw [r.average_test t₀ b,factor,scale]
  have y := area_pos
  field_simp

end
end Theory.MassUV
