import math.MassAsymptotic
import physics.MassCount

/-!
# From the trace asymptotic to the invariant-mass counting law

For the scalar kernel with no overall prefactor the coefficient in the
counting law is the short-distance coefficient divided by 2304. The
forward and backward differences are taken at fixed fractional steps,
then the step tends to zero. The spectral measure may charge the cutoff.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

variable {μ : Measure ℝ} {F : ℝ → ℝ} {a c h t : ℝ}

theorem approx_limit (r : Law F μ) (p : 0 < a) (k : short F a) (b : 0 < c) (u : 0 < h) :
    Tendsto (approx μ c h) (𝓝[>] 0) (𝓝 (fifth a c h)) := by
  have j := smooth_count r p k (show 0 < c+2*h by positivity)
  have l := smooth_count r p k (show 0 < c+h by positivity)
  have m := ((j.sub (l.const_mul 2)).add (smooth_count r p k b)).div_const (2*h^2)
  rw [fifth_eq u] at m
  refine m.congr fun x => ?_
  unfold approx change
  ring

theorem approx_bracket (r : Law F μ) (w : 0 < t) (u : 0 < h) (v : 0 < 1-2*h) :
    approx μ (1-2*h) h t ≤ factor t*count μ t ∧
    factor t*count μ t ≤ approx μ 1 h t := by
  obtain ⟨q,b⟩ := r.bracket w u v
  have y : 0 ≤ factor t := by unfold factor; positivity
  have j : 0 < 2*h^2 := by positivity
  rw [approx,approx,div_le_iff₀ j,le_div_iff₀ j,mul_right_comm (factor t) (count μ t),
    mul_assoc (factor t) (2*h^2)]
  exact ⟨mul_le_mul_of_nonneg_left q y,mul_le_mul_of_nonneg_left b y⟩

theorem counting (r : Law F μ) (p : 0 < a) (k : short F a) :
    Tendsto (fun t => factor t*count μ t) (𝓝[>] 0) (𝓝 (a/2304)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨h,u,v,q,b⟩ := fifth_small a e
  have j := (approx_limit r p k v u).eventually (lt_mem_nhds q)
  have l := (approx_limit r p k one_pos u).eventually (gt_mem_nhds b)
  filter_upwards [self_mem_nhdsWithin,j,l] with t w g d
  obtain ⟨y,z⟩ := approx_bracket r w u v
  have low : a/2304-ε < factor t*count μ t := lt_of_lt_of_le g y
  have high : factor t*count μ t < a/2304+ε := lt_of_le_of_lt z d
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem ultraviolet (r : Law F μ) (p : 0 < a) (k : short F a) :
    Tendsto (fun R : ℝ => (Real.log R)^2 / R^6 * μ.real (Iic R)) atTop (𝓝 (a/2304)) := by
  refine ((counting r p k).comp tendsto_inv_atTop_nhdsGT_zero).congr fun R => ?_
  simp only [Function.comp_apply,count,factor,inv_inv,inv_pow,div_eq_mul_inv]
  ring

end
end Theory.MassUV
