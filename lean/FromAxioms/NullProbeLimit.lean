import FromAxioms.NullSymplectic

/-!
# Removing the rapidity and transverse regulators

For a smooth positive-frequency packet the longitudinal cutoff is
eventually immaterial, including after any fixed translation of its
endpoints. The shrinking transverse average reads out the wave function
at its center.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

open Metric

theorem unit_conj (a : ℝ) : conj (LightFront.unit a) = LightFront.unit (-a) := by
  simp [LightFront.unit,← exp_conj]

namespace Mode

variable (v : Mode)

theorem ray_inner (a u : ℝ) :
    Tendsto (fun n => ⟪longitudinalPhase u (ray a n),v.ket⟫_ℂ)
      atTop (𝓝 (∫ r, LightFront.unit (-momentum r*u) * v.amplitude r)) := by
  let F (n : ℕ) (r : ℝ) :=
    LightFront.unit (-momentum r*u) * v.amplitude r * conj (gaussian n ((r:ℂ)+a))
  have lim : Tendsto (fun n => ∫ r, F n r) atTop
      (𝓝 (∫ r, LightFront.unit (-momentum r*u) * v.amplitude r)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => Continuous.aestronglyMeasurable ?_)
      (v.integrable.norm.mul_const (Real.exp ((π/4)^2))) (fun n => ?_) ?_
    · have := v.continuous
      unfold F gaussian LightFront.unit momentum
      fun_prop
    · filter_upwards with r
      simp only [F,norm_mul,unit_norm,one_mul,norm_conj]
      exact mul_le_mul_of_nonneg_left (gaussian_bound n _ (by simp; positivity)) (norm_nonneg _)
    filter_upwards with r
    have h := (continuous_conj.tendsto _).comp (gaussian_tendsto ((r:ℂ)+a))
    simpa [Function.comp_def,F] using h.const_mul (LightFront.unit (-momentum r*u) * v.amplitude r)
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ray_ae a n,rotate_ae (momentum_meas.mul_const u) (ray a n),v.ket_ae]
    with p h e b
  rw [longitudinalPhase,e,h,b,RCLike.inner_apply,map_mul,unit_conj,← neg_mul]
  unfold F
  ring

end Mode

abbrev Sheet := 𝓢(Plane,ℂ)

theorem transverse_inner (g : Sheet) (z : ℂ) (n : ℕ) :
    ⟪transverse z n,g.toLp 2 volume⟫_ℂ = (∫ p in window z n, g p)/(area n:ℂ) := by
  rw [transverse,L2.inner_indicatorConstLp_eq_inner_setIntegral,RCLike.inner_apply,map_inv₀,
    conj_ofReal,div_eq_mul_inv]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (g.coeFn_toLp 2 volume))

theorem transverse_limit (g : Sheet) (z : ℂ) :
    Tendsto (fun n => ⟪transverse z n,g.toLp 2 volume⟫_ℂ) atTop (𝓝 (g (z.re,z.im))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let c := g (z.re,z.im)
  have h : Continuous (fun y : ℂ => g (y.re,y.im)) :=
    g.continuous.comp (continuous_re.prodMk continuous_im)
  filter_upwards [window_shrink z (h.continuousAt.preimage_mem_nhds
    (ball_mem_nhds c (half_pos he)))] with n hn
  have e := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun p => g p - c)
    (C:=ε/2) (window_finite z n) (fun p hp => by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hn p hp)).le)
  rw [integral_sub g.integrable.integrableOn (integrableOn_const (window_finite z n).ne),
    setIntegral_const,real_smul,window_area] at e
  rw [transverse_inner,dist_eq_norm,div_sub' (ofReal_ne_zero.mpr (area_pos n).ne'),
    norm_div,norm_real,Real.norm_of_nonneg (area_pos n).le,div_lt_iff₀ (area_pos n)]
  exact e.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (area_pos n))

theorem probe_T (C : Cut) (ℏ : ℝ) (z : ℂ) (u a : ℝ) (n : ℕ) (x : One) :
    ⟪probe C ℏ z u a n,C.T x⟫_ℂ = ⟪probe Cut.origin ℏ z u a n,x⟫_ℂ := by
  rw [probe,probe,LinearIsometryEquiv.inner_map_map,Cut.origin_T]

theorem probe_tensor (C : Cut) (v : Mode) (g : Sheet) (ℏ : ℝ) (z : ℂ) (u a : ℝ) :
    Tendsto (fun n => ⟪probe C ℏ z u a n,C.T (tensor v.ket (g.toLp 2 volume))⟫_ℂ)
      atTop (𝓝 (v.potential ℏ u * g (z.re,z.im))) := by
  have h := ((v.ray_inner a u).const_mul (I * κ ℏ)).mul (transverse_limit g z)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [probe,LinearIsometryEquiv.inner_map_map,map_smul,along_tensor,inner_smul_left,
    tensor_inner,map_mul,map_neg,conj_I,conj_ofReal,neg_neg,mul_assoc]

end
end FromAxioms.NullStress
