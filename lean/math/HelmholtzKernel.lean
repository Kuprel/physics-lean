import math.BornKernel
import math.YukawaSource

/-!
# The outgoing fundamental solution of the Helmholtz operator

Continue the screened Poisson identity in the open right half-plane
and pass to its boundary under an integrable majorant.
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

open Laplacian
open scoped SchwartzMap
abbrev Test := 𝓢(Three,ℂ)

def screened (z : ℂ) (x : Three) := exp (-(z * ↑‖x‖)) * (↑‖x‖ : ℂ)⁻¹
def pair (φ : Test) (z : ℂ) := ∫ x, screened z x * φ x

theorem screened_le {z : ℂ} (hz : 0 ≤ z.re) (x : Three) :
    ‖screened z x‖ ≤ ‖x‖⁻¹ := by
  unfold screened
  rw [norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_norm]
  apply mul_le_of_le_one_left (by positivity)
  rw [norm_exp,Real.exp_le_one_iff,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact neg_nonpos.mpr (by positivity)

theorem pair_majorant (φ : Test) : Integrable (fun x => ‖x‖⁻¹ * ‖φ x‖) := by
  simpa only [pow_one] using QEDCoulomb.inverse_power_integrable φ 1 (by decide)

theorem pair_integrable {z : ℂ} (hz : 0 ≤ z.re) (φ : Test) :
    Integrable (fun x => screened z x * φ x) := by
  refine (pair_majorant φ).mono' (by unfold screened; fun_prop) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (screened_le hz x) (norm_nonneg _)

theorem pair_analytic (φ : Test) : AnalyticOnNhd ℂ (pair φ) {z | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  let F (w : ℂ) (x : Three) := screened w x * φ x
  let D (w : ℂ) (x : Three) := - (↑‖x‖ : ℂ) * F w x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ho.mem_nhds hz) ?_ (pair_integrable (le_of_lt hz) φ) ?_ ?_
    (φ.integrable (μ := volume)).norm ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards with w
    unfold F screened
    fun_prop
  · unfold D F screened
    fun_prop
  · filter_upwards with x
    intro w hw
    unfold D F
    rw [norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_norm,norm_mul,← mul_assoc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (screened_le (le_of_lt hw) x) (norm_nonneg _)).trans
      mul_inv_le_one
  · filter_upwards with x
    intro w _
    have hd := (((((hasDerivAt_id' w).mul_const (↑‖x‖:ℂ)).neg).cexp).mul_const
      (↑‖x‖:ℂ)⁻¹).mul_const (φ x)
    convert! hd using 1
    unfold D F screened
    simp only [Pi.neg_apply]
    ring


theorem real_source (φ : Test) {m : ℝ} (hm : 0 ≤ m) :
    pair (-(Δ φ)) m + (m:ℂ)^2 * pair φ m = (4*π:ℝ) * φ 0 := by
  have h : 0 ≤ (m:ℂ).re := hm
  unfold pair
  rw [← integral_const_mul,← integral_add (pair_integrable h _)
    ((pair_integrable h _).const_mul _)]
  conv_rhs => rw [← YukawaSource.point_source hm φ,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [YukawaSource.kernel,YukawaSource.radial,YukawaSource.operator,real_smul,
    add_apply,smul_apply,screened]
  push_cast
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem complex_source (φ : Test) {z : ℂ} (hz : 0 < z.re) :
    pair (-(Δ φ)) z + z^2 * pair φ z = (4*π:ℝ) * φ 0 := by
  have ha : AnalyticOnNhd ℂ (fun w => pair (-(Δ φ)) w + w^2 * pair φ w)
      {w | 0 < w.re} :=
    (pair_analytic _).add ((analyticOnNhd_id.pow 2).mul (pair_analytic _))
  refine ha.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => (4*π:ℝ) * φ 0) analyticOnNhd_const
    (convex_halfSpace_gt reCLM.isLinear 0).isPreconnected
    (z₀ := 1) (by simp) ?_ hz
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ofReal_ne_one.mpr (ne_of_gt ht)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact real_source φ (le_trans zero_le_one (le_of_lt ht))



theorem boundary (φ : Test) {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun t : ℝ => pair φ (↑t + z)) (𝓝[>] 0) (𝓝 (pair φ z)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ (pair_majorant φ) ?_
  · filter_upwards with t
    unfold screened
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply screened_le
    rw [add_re,ofReal_re,hz,add_zero]
    exact le_of_lt ht
  · filter_upwards with x
    have hc : Continuous (fun t : ℝ => screened (↑t + z) x * φ x) := by
      unfold screened
      fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Outgoing boundary value. The normalization of the point source
is 4π because the kernel does not include its reciprocal. -/
theorem helmholtz (φ : Test) (p : ℝ) :
    (∫ x, green p x * (-(Δ φ)) x) - (p:ℂ)^2 * (∫ x, green p x * φ x) =
      (4*π:ℝ) * φ 0 := by
  let z := -(p:ℂ) * I
  have hz : z.re = 0 := by simp [z]
  have ht : Tendsto (fun t : ℝ => (↑t + z : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((continuous_ofReal.tendsto 0).add_const z).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h : pair (-(Δ φ)) z + z^2 * pair φ z = (4*π:ℝ) * φ 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((boundary (-(Δ φ)) hz).add ((ht.pow 2).mul (boundary φ hz))) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hw : 0 < (↑t+z : ℂ).re := by rw [add_re,hz,ofReal_re,add_zero]; exact ht
    exact complex_source φ hw
  have he : screened z = green p := by
    ext x : 1
    unfold screened green z
    push_cast
    ring_nf
  have hp : z^2 = -(p:ℂ)^2 := by simp [z,mul_pow]
  simpa only [pair,he,hp,neg_mul,sub_eq_add_neg] using h



end
end Theory.SchrodingerMath.Born
