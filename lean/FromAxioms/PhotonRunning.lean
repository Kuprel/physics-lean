import FromAxioms.QEDSubtracted

/-!
# Charge running and decoupling in zero-momentum subtraction

The variable s is squared Euclidean momentum and t = s/m². Work to
one-loop order in the charge, expanding the inverse square root of
the photon kinetic coefficient to first order. This avoids extrapolating
a resummation through a Landau pole.
-/
namespace FromAxioms.PhotonRunning
open Real Filter Topology Set MeasureTheory QEDLoop
noncomputable section

def charge (e m s : ℝ) := e * (1 - renormalizedPi e m s / 2)

def shape (t : ℝ) := ∫ x in (0:ℝ)..1, u x * log (1 + u x*t)

private theorem bounds {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : 0 ≤ u x ∧ u x ≤ 1 := by
  unfold u
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),by nlinarith [sq_nonneg (x-1/2)]⟩

theorem from_photon (e : ℝ) {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    charge e m s - e = e^3/(4*π^2) * shape (s/m^2) := by
  have eq : renormalizedPi e m s = loopFactor e * (-8 * shape (s/m^2)) := by
    rw [renormalizedPi,shape,← intervalIntegral.integral_const_mul (-8:ℝ)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hu := (bounds hx).1
    have np : 0 < photonD (m^2) s x := by unfold photonD; positivity
    have h : 1 + u x*(s/m^2) = photonD (m^2) s x / m^2 := by
      unfold photonD; field_simp
    dsimp
    rw [h,log_div np.ne' (by positivity)]
    ring
  rw [charge,eq,loopFactor]
  ring

theorem subtraction (e : ℝ) {m : ℝ} (hm : 0 < m) : charge e m 0 = e := by
  have h := from_photon e hm (le_refl 0)
  simpa [shape,sub_eq_zero] using h

private theorem integral_u : (∫ x in (0:ℝ)..1, u x) = 1/6 := by
  have eq (x : ℝ) : u x = x^1 - x^2 := by unfold u; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),integral_pow,integral_pow]
  norm_num

private theorem integral_sq : (∫ x in (0:ℝ)..1, u x ^ 2) = 1/30 := by
  have eq (x : ℝ) : u x ^ 2 = x^2 - 2*x^3 + x^4 := by unfold u; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  norm_num

private theorem shape_int {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun x => u x * log (1+u x*t)) volume 0 1 := by
  have c : Continuous u := by unfold u; fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply c.continuousOn.mul
  exact ContinuousOn.log (by fun_prop) (fun x hx => by
    have := (bounds hx).1
    positivity)

theorem low_bound {t : ℝ} (ht : 0 ≤ t) :
    (1/30)*t / (1+t) ≤ shape t ∧ shape t ≤ (1/30)*t := by
  have cu : Continuous u := by unfold u; fun_prop
  have ci : IntervalIntegrable (fun x => u x^2*t) volume 0 1 :=
    (show Continuous (fun x => u x^2*t) by fun_prop).intervalIntegrable _ _
  rw [← integral_sq,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_div]
  refine ⟨intervalIntegral.integral_mono_on zero_le_one (ci.div_const _) (shape_int ht) ?_,
    intervalIntegral.integral_mono_on zero_le_one (shape_int ht) ci ?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := bounds hx
    have z : 0 < 1+u x*t := by positivity
    have h := log_le_sub_one_of_pos (inv_pos.mpr z)
    rw [log_inv] at h
    have h1 : u x*t / (1+t) ≤ log (1+u x*t) := by
      apply le_trans (div_le_div_of_nonneg_left (by positivity) z
        (show 1+u x*t ≤ 1+t by nlinarith))
      rw [show u x*t / (1+u x*t) = 1 - (1+u x*t)⁻¹ by field_simp; ring]
      linarith
    exact le_trans (le_of_eq (show u x^2*t/(1+t) = u x*(u x*t/(1+t)) by ring))
      (mul_le_mul_of_nonneg_left h1 a)
  · intro x hx
    have a := (bounds hx).1
    have h := log_le_sub_one_of_pos (show 0 < 1+u x*t by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h a]

theorem high_bound {t : ℝ} (ht : 0 ≤ t) :
    (1/6)*log (1+t) - 1 ≤ shape t ∧ shape t ≤ (1/6)*log (1+t) := by
  have cu : Continuous u := by unfold u; fun_prop
  have ci : IntervalIntegrable (fun x => u x * log (1+t)) volume 0 1 :=
    (cu.mul continuous_const).intervalIntegrable _ _
  have id : (∫ _ in (0:ℝ)..1, (1:ℝ)) = 1 := by simp
  rw [← integral_u,← intervalIntegral.integral_mul_const]
  constructor
  · conv_lhs => rhs; rw [← id]
    rw [← intervalIntegral.integral_sub ci intervalIntegrable_const]
    apply intervalIntegral.integral_mono_on zero_le_one (ci.sub intervalIntegrable_const) (shape_int ht)
    intro x hx
    obtain ⟨a,b⟩ := bounds hx
    have z : 0 < 1+u x*t := by positivity
    have h := log_le_sub_one_of_pos (show 0 < (1+t)/(1+u x*t) by positivity)
    rw [log_div (by positivity) z.ne'] at h
    have bound : u x * ((1+t)/(1+u x*t)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ z]
      linarith
    linarith [mul_le_mul_of_nonneg_left h a]
  · apply intervalIntegral.integral_mono_on zero_le_one (shape_int ht) ci
    intro x hx
    obtain ⟨a,b⟩ := bounds hx
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by nlinarith)) a

theorem low_limit : Tendsto (fun t => shape t / t) (𝓝[>] 0) (𝓝 (1/30)) := by
  have l : Tendsto (fun t : ℝ => (1/30)/(1+t)) (𝓝[>] 0) (𝓝 (1/30)) := by
    have lt : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using! (tendsto_const_nhds (x := (1/30:ℝ))).div (lt.const_add 1) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [le_div_iff₀ (show 0 < t from ht),div_mul_eq_mul_div]
    exact (low_bound (le_of_lt ht)).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_le_iff₀ (show 0 < t from ht)).mpr (low_bound (le_of_lt ht)).2

theorem high_limit :
    Tendsto (fun t => shape t / log (1+t)) atTop (𝓝 (1/6)) := by
  have loglim : Tendsto (fun t : ℝ => log (1+t)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have l : Tendsto (fun t : ℝ => 1/6 - 1/log (1+t)) atTop (𝓝 (1/6)) := by
    simpa using! (tendsto_const_nhds (x := (1/6:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop loglim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have pos := log_pos (show 1 < 1+t by linarith)
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    exact (high_bound ht.le).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (div_le_iff₀ (log_pos (show 1 < 1+t by linarith))).mpr (high_bound ht.le).2

/-- At small momentum the entire shift is suppressed by s/m². -/
theorem decoupling (e : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun s => (charge e m s - e)/(s/m^2)) (𝓝[>] 0) (𝓝 (e^3/(120*π^2))) := by
  have t : Tendsto (fun s : ℝ => s/m^2) (𝓝[>] 0) (𝓝[>] 0) := by
    have l : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using! l.div_const (m^2), by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact div_pos (show 0 < s from hs) (sq_pos_of_pos hm)⟩
  rw [show e^3/(120*π^2) = e^3/(4*π^2)*(1/30) by ring]
  apply ((low_limit.comp t).const_mul (e^3/(4*π^2))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,from_photon e hm (le_of_lt hs),mul_div_assoc]

/-- Above threshold the logarithm is in squared momentum, in mass units. -/
theorem logarithmic (e : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun s => (charge e m s - e)/log (1+s/m^2)) atTop (𝓝 (e^3/(24*π^2))) := by
  have t : Tendsto (fun s : ℝ => s/m^2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  rw [show e^3/(24*π^2) = e^3/(4*π^2)*(1/6) by ring]
  apply ((high_limit.comp t).const_mul (e^3/(4*π^2))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,from_photon e hm hs,mul_div_assoc]

end
end FromAxioms.PhotonRunning
