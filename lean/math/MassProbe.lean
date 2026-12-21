import math.MassAbel
import math.MassScaling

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

def clamp (c z : ℝ) := max z (exp (-√c))
def testFn (c z : ℝ) := probe c (-log (clamp c z))/clamp c z
def factor (t : ℝ) := t^6*(log t⁻¹)^2
def quadraticMoment (μ : Measure ℝ) (t c : ℝ) := ∫ x, square c ((t*x)^2) ∂μ

variable {μ : Measure ℝ} {F : ℝ → ℝ} {c t a x : ℝ}

theorem clamp_pos (c z : ℝ) : 0 < clamp c z := (exp_pos _).trans_le (le_max_right _ _)

theorem test_cont (c : ℝ) : Continuous (testFn c) := by
  have k : Continuous (clamp c) := by unfold clamp; fun_prop
  have p := fun z => (clamp_pos c z).ne'
  have h : Continuous (probe c) := by unfold probe; fun_prop
  exact (h.comp (k.log p).neg).div k p

theorem read_test (b : 0 < c) (y : ℝ) : exp (-y)*testFn c (exp (-y)) = probe c y := by
  rcases le_total y (√c) with h|h
  · have k : clamp c (exp (-y)) = exp (-y) := max_eq_left (exp_le_exp.mpr (neg_le_neg h))
    rw [testFn,k,log_exp,neg_neg,mul_div_cancel₀ _ (exp_pos _).ne']
  have k : clamp c (exp (-y)) = exp (-√c) := max_eq_right (exp_le_exp.mpr (neg_le_neg h))
  have q : c ≤ y^2 := by
    have v := pow_le_pow_left₀ (Real.sqrt_nonneg c) h 2
    rwa [Real.sq_sqrt b.le] at v
  rw [testFn,k,log_exp,neg_neg,probe,probe,Real.sq_sqrt b.le,sub_self,Real.sqrt_zero,
    Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr q)]
  ring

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
