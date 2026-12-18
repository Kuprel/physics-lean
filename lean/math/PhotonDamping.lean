import math.PhotonDecay

/-!
# Taking the spacelike limit after smearing

A real part estimate bounds the absolute value of the damped kernel by
the reciprocal spacelike interval. Quadratic vanishing cancels that
denominator. The limit is symmetric under interchange of the two tests.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory SpinFrame SpinStatistics ScalarField Filter Topology

theorem bound {ε : ℝ} (he : 0 < ε) {x : Four} (hx : 0 < interval x) :
    ‖value ε x‖ ≤ (interval x)⁻¹ := by
  rw [formula he,one_div,norm_inv]
  rw [← one_div,← one_div (interval x)]
  apply one_div_le_one_div_of_le hx
  apply le_trans _ (Complex.re_le_norm _)
  rw [← distance]
  simp [sq,Complex.sub_re,Complex.mul_re,Complex.mul_im]
  nlinarith [sq_nonneg ε]

theorem limit {x : Four} (h : 0 < interval x) :
    Tendsto (fun ε => value ε x) (𝓝[>] 0) (𝓝 (interval x : ℂ)⁻¹) := by
  have e : (radius x : ℂ)^2 - ((x 0 : ℂ) - (0:ℂ)*Complex.I)^2 = (interval x : ℂ) := by
    rw [zero_mul,sub_zero,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,distance]
  have a : Tendsto (fun ε : ℝ => (radius x : ℂ)^2 - ((x 0 : ℂ) - ε*Complex.I)^2)
      (𝓝[>] 0) (𝓝 (interval x : ℂ)) := by
    rw [← e]
    simpa using ((show Continuous (fun ε : ℝ =>
      (radius x : ℂ)^2 - ((x 0 : ℂ) - ε*Complex.I)^2) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply (a.inv₀ (Complex.ofReal_ne_zero.mpr h.ne')).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [formula hε,one_div]

def smear (ε : ℝ) (f g : Scalar) (p : Four × Four) :=
  f p.1 * g p.2 * value ε (p.2-p.1)

def pairing (f g : Scalar) :=
  ∫ p : Four × Four, f p.1 * g p.2 * (interval (p.2-p.1) : ℂ)⁻¹

variable {f g : Scalar}

theorem smear_bound (h : Apart f g) {ε : ℝ} (he : 0 < ε) (p : Four × Four) :
    ‖smear ε f g p‖ ≤ ‖f p.1‖ * major g p.2 := by
  by_cases hx : f p.1 = 0
  · simp [hx,smear]
  rw [smear,norm_mul,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hy : g p.2 = 0
  · simpa [hy] using major_nonneg g p.2
  have s := h p.1 p.2 hx hy
  exact (mul_le_mul_of_nonneg_left (bound he s) (norm_nonneg _)).trans
    (by rw [← div_eq_mul_inv];exact (div_le_iff₀ s).mpr (suppress h hx hy))

theorem smear_limit (h : Apart f g) :
    Tendsto (fun ε => ∫ p, smear ε f g p) (𝓝[>] 0) (𝓝 (pairing f g)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : Four × Four => ‖f p.1‖ * major g p.2) ?_ ?_
    (f.integrable.norm.mul_prod (major_integrable g)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have a : Measurable (value ε) := by
      simp_rw [funext (formula hε)]
      unfold radius
      fun_prop
    exact (((f.continuous.comp continuous_fst).mul
      (g.continuous.comp continuous_snd)).measurable.mul
        (a.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε using .of_forall (smear_bound h hε)
  · filter_upwards with p
    by_cases fx : f p.1 = 0
    · simp [smear,fx]
    by_cases gy : g p.2 = 0
    · simp [smear,gy]
    exact tendsto_const_nhds.mul (limit (h p.1 p.2 fx gy))

theorem symmetric (f g : Scalar) : pairing f g = pairing g f := by
  have e : MeasurePreserving (MeasurableEquiv.prodComm (α := Four) (β := Four)) :=
    Measure.measurePreserving_swap
  rw [pairing,pairing,← e.integral_comp']
  apply integral_congr_ae
  filter_upwards with p
  change f p.2 * g p.1 * (interval (p.1-p.2) : ℂ)⁻¹ =
    g p.1 * f p.2 * (interval (p.2-p.1) : ℂ)⁻¹
  rw [← neg_sub p.1 p.2,interval_neg,mul_comm (f p.2)]

end
end Theory.MaxwellReadings.LightKernel
