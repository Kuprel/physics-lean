import FromAxioms.ResetStress

/-!
# Removing the regulator before taking the stress derivative

Use the symmetric principal value. Since the vacuum kernel is odd,
subtracting the central value on a symmetric integration interval
does not affect any symmetric cutoff. Both the pulse and its first
derivative are Lipschitz on the required compact set.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def centered (K f : ℝ → ℝ) (v t : ℝ) := K t * (f (v-t) - f v)

def principal (K f : ℝ → ℝ) (v : ℝ) := ∫ t in (-2:ℝ)..2, centered K f v t

def Controlled (f : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (-1:ℝ) 2, ∀ t ∈ Icc (-2:ℝ) 2, |f (v-t) - f v| ≤ 100*|t|

theorem q_bounds (v : ℝ) : 0 ≤ q v ∧ q v ≤ 1 := by
  unfold q
  exact ⟨le_max_left _ _,max_le zero_le_one (by nlinarith [sq_nonneg (v-1/2)])⟩

theorem q_change {v t : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (ht : t ∈ Icc (-2:ℝ) 2) :
    |q (v-t) - q v| ≤ 5*|t| := by
  rw [q,q,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show (v-t)*(1-(v-t))-v*(1-v) = (2*v-1-t)*t by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr (by constructor <;> linarith [hv.1,hv.2,ht.1,ht.2])) (abs_nonneg _)

theorem pulse_control : Controlled pulse := by
  intro v hv t ht
  have ha := q_bounds (v-t)
  have hb := q_bounds v
  rw [pulse,pulse,sq_sub_sq]
  rw [abs_mul,abs_of_nonneg (add_nonneg ha.1 hb.1)]
  nlinarith [mul_le_mul (q_change hv ht) (add_le_add ha.2 hb.2)
    (add_nonneg ha.1 hb.1) (by positivity),abs_nonneg t]

theorem rate_control : Controlled rate := by
  intro v hv t ht
  have hq := q_change hv ht
  have hb : |1-2*(v-t)| ≤ 7 := abs_le.mpr (by
    constructor <;> linarith [hv.1,hv.2,ht.1,ht.2])
  rw [show rate (v-t)-rate v =
      2*(q (v-t)-q v)*(1-2*(v-t)) + 4*q v*t by unfold rate; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (q_bounds v).1]
  norm_num
  nlinarith [mul_le_mul hq hb (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right (q_bounds v).2 (abs_nonneg t),abs_nonneg t]

theorem pv_meas (R : ℝ) : Measurable (pv R) := by
  unfold pv
  exact (atten_cont.measurable.comp (by fun_prop)).div (by fun_prop)

theorem pv_bound (R t : ℝ) : |pv R t| * (100*|t|) ≤ 100 / (2*π) := by
  have ht := atten_bounds (R*t/2)
  rw [pv,abs_div,abs_mul,abs_of_pos ht.1,abs_of_pos (by positivity : 0 < 2*π)]
  by_cases h : t = 0
  · subst t
    simp
    positivity
  · have he := abs_pos.mpr h
    field_simp
    linarith [ht.2]

theorem centered_meas {K f : ℝ → ℝ} (hk : Measurable K) (hf : Continuous f) (v : ℝ) :
    Measurable (centered K f v) :=
  hk.mul ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable

theorem centered_bound {f : ℝ → ℝ} (hf : Controlled f) (R : ℝ)
    {v t : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) (ht : t ∈ uIoc (-2:ℝ) 2) :
    ‖centered (pv R) f v t‖ ≤ 100 / (2*π) := by
  rw [uIoc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at ht
  rw [centered,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf v hv t (Ioc_subset_Icc_self ht)) (abs_nonneg _)).trans
    (pv_bound R t)


theorem principal_deriv (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (principal (pv R) pulse) (principal (pv R) rate v) v := by
  have h₁ : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hm (x) := (centered_meas (pv_meas R) pulse_cont x)
  have hi : IntervalIntegrable (centered (pv R) pulse v) volume (-2) 2 :=
    (intervalIntegrable_const (c := 100/(2*π))).mono_fun' (hm v).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          exact centered_bound pulse_control R h₁ ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-2:ℝ)) (b := 2) (μ := volume) (x₀ := v)
    (F := centered (pv R) pulse) (F' := centered (pv R) rate)
    (bound := fun _ => 100/(2*π)) (isOpen_Ioo.mem_nhds h₁)
    (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) hi
    (centered_meas (pv_meas R) rate_cont v).aestronglyMeasurable
    (Eventually.of_forall fun t ht _ hx => centered_bound rate_control R hx ht)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => by
      simpa [centered] using! (((pulse_rate (x-t)).comp x
        ((hasDerivAt_id' x).sub_const t)).fun_sub (pulse_rate x)).const_mul (pv R t))).2

theorem regular_odd (R d t : ℝ) : regular R d (-t) = -regular R d t := by
  have he (z : ℝ) : atten (-z) = atten z := by
    by_cases h : z = 0
    · simp [h]
    rw [atten_eq (neg_ne_zero.mpr h),atten_eq h,sinh_neg,neg_div_neg_eq]
  simp only [regular,mul_neg,neg_div,he,neg_sq]

theorem center_regular (R : ℝ) {d : ℝ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0)
    {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 2) :
    principal (regular R d) f v = smear (regular R d) f v := by
  have hc := regular_cont R hd
  have hz := intervalIntegral.integral_comp_sub_left (a := (-2:ℝ)) (b := 2) (regular R d) 0
  simp only [zero_sub,neg_neg,regular_odd,intervalIntegral.integral_neg] at hz
  have h₀ : (∫ t in (-2:ℝ)..2, regular R d t) = 0 := by linarith
  rw [shift hv _ hs,principal]
  simp only [centered,mul_sub]
  have h₁ : Continuous (fun t => regular R d t * f (v-t)) := hc.mul (hf.comp (continuous_const.sub continuous_id))
  have h₂ : Continuous (fun t => regular R d t * f v) := hc.mul continuous_const
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,h₀,zero_mul,sub_zero]


theorem principal_limit (R : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : Controlled f)
    (hs : ∀ w ∉ Ioc (0:ℝ) 1, f w = 0) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (fun d => smear (regular R d) f v) (𝓝[>] 0) (𝓝 (principal (pv R) f v)) := by
  have hx : v ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  suffices h : Tendsto (fun d => principal (regular R d) f v)
      (𝓝[>] 0) (𝓝 (principal (pv R) f v)) by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact center_regular R hd hf hs hx
  have he (d t : ℝ) : centered (regular R d) f v t =
      centered (pv R) f v t * (t^2 / (t^2+d^2)) := by
    by_cases ht : t = 0
    · simp [centered,ht]
    have hp : 0 < t^2+d^2 := by positivity
    unfold centered regular pv
    field_simp
  unfold principal
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 100/(2*π))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (centered_meas (regular_cont R hd).measurable hf v).aestronglyMeasurable
  · filter_upwards with d
    filter_upwards with t ht
    rw [he,norm_mul,Real.norm_eq_abs (t^2 / _),abs_of_nonneg (by positivity : 0 ≤ t^2/(t^2+d^2))]
    exact (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))).trans (centered_bound hb R hx ht)
  · exact intervalIntegrable_const
  · filter_upwards with t _
    by_cases ht : t = 0
    · simp [ht,centered]
    simp_rw [he]
    have hp := pow_ne_zero 2 ht
    have hc : ContinuousAt (fun d : ℝ => centered (pv R) f v t * (t^2 / (t^2+d^2))) 0 :=
      continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp))
    simpa [hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem principal_flux (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (principal (pv R) rate v * pulse v - rate v * principal (pv R) pulse v) / mass =
      flux R v := by
  have hf (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 ∧ rate w = 0 := by
    by_cases he : w = 0
    · simp [he,pulse,q,rate]
    exact support (fun h => hw ⟨lt_of_le_of_ne h.1 (Ne.symm he),h.2⟩)
  have ht := principal_limit R rate_cont rate_control (fun w hw => (hf w hw).2) hv
  have hp := principal_limit R pulse_cont pulse_control (fun w hw => (hf w hw).1) hv
  apply tendsto_nhds_unique _ (reset_limit R (fun _ _ => 0) (fun _ => 0) 0 hv)
  apply (((ht.mul_const (pulse v)).sub (hp.const_mul (rate v))).div_const mass).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (differentiated (regular_cont R hd) (fun _ => 0) 0 0 hv).deriv.symm


end
end FromAxioms.LocalReset
