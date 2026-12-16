import FromAxioms.ResetSampling

/-!
# Computing the vacuum contraction used in the stress

Evaluate the imaginary part on the actual normalized mode and a
Poisson test. The calculation uses the L² projection, including at
points on either side of a cut.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def legIm (R a s : ℝ) := (⟪probe a s,filled (orbital R)⟫_ℂ).im
def jac (R v : ℝ) := √(J R v) * √mass

variable {a R v : ℝ}

theorem mode_value (hr : 0 < R) (v : ℝ) :
    localMode R (x R v) = pulse v / jac R v := by
  by_cases hv : v ∈ Icc (0:ℝ) 1
  · have hp := positive hr v
    rw [jac,mul_comm,div_mul_eq_div_div]
    exact (eq_div_iff (sqrt_pos.mpr hp).ne').mpr (same_mode hr hv)
  have ht : x R v ∉ Icc (0:ℝ) 1 := fun h => hv (by
    simpa only [chart_x hr] using chart_maps hr h)
  simp [localMode,ht,(support hv).1]

theorem leg_integral (hr : 0 < R) (ha : 0 < a) (s : ℝ) :
    legIm R a s = ∫ y in (0:ℝ)..1, localMode R y * (minusSea a (s-y)).im := by
  rw [legIm,← filled_sym,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (filled (probe a s)) (orbital R)
  refine (Complex.imCLM.integral_comp_comm hi).symm.trans ?_
  rw [← on_slab (f := fun y => localMode R y * (minusSea a (s-y)).im)
    (fun y hy => by simp [localMode,hy])]
  apply integral_congr_ae
  filter_upwards [orbital_ae hr,half_ae ha s] with y hf hk
  rw [hk,hf,RCLike.inner_apply,flip_sea ha]
  simp

theorem leg_scale (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    legIm R a (x R v) * jac R v = -affineSea R a v := by
  let F := fun y => localMode R y * (minusSea a (x R v-y)).im
  have hc : Continuous F := by
    apply (mode_cont hr).mul
    simp_rw [imaginary ha]
    exact (show Continuous (fun y => -(x R v-y)) by fun_prop).div (by fun_prop)
      (fun y => by dsimp; positivity)
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun w _ => x_rate R w) (J_cont R).continuousOn hc
  rw [(ends hr).1,(ends hr).2] at he
  rw [leg_integral hr ha]
  change (∫ y in (0:ℝ)..1, F y) * _ = _
  rw [← he,← intervalIntegral.integral_mul_const,affineSea,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [Function.comp_apply,F]
  rw [mode_value hr,jac,jac,Real.sqrt_mul (positive hr v).le]
  have hj := positive hr w
  have hm := mass_pos
  have hw := sq_sqrt hj.le
  field_simp
  nlinarith [congrArg (fun r => r * (minusSea a (x R v - x R w)).im *
    pulse w * √(J R v)) hw]

theorem leg_limit (hr : 0 < R) (hv : v ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => legIm R a (x R v)) (𝓝[>] 0)
      (𝓝 (-principal (pv R) pulse v / jac R v)) := by
  apply ((affine_vacuum hr hv).neg.div_const (jac R v)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : 0 < jac R v := mul_pos (sqrt_pos.mpr (positive hr _)) (sqrt_pos.mpr mass_pos)
  exact ((eq_div_iff h.ne').mpr (leg_scale hr ha v)).symm


end
end FromAxioms.LocalReset
