import FromAxioms.ResetPrincipal

/-!
# Using one common frequency cutoff in the affine coordinate

The constant affine regulator breaks translation invariance after
the change of coordinate. Pair positive and negative displacements
to bound the resulting asymmetric term.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def gap (R v t : ℝ) := x R v - x R (v-t)
def ratio (a u : ℝ) := u^2 / (u^2 + a^2)

theorem ratio_bounds (a u : ℝ) : ratio a u ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,div_le_one_of_le₀
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)⟩

theorem reverse_gap (R v t : ℝ) : gap R v (-t) = -exp (-R*t) * gap R v t := by
  unfold gap x
  rw [show -R*(v-t) = -R*v+R*t by ring,show -R*(v- -t) = -R*v + -R*t by ring,
    exp_add,exp_add,neg_mul R t,exp_neg]
  have h := exp_pos (R*t)
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem ratio_change {a R t : ℝ} (ha : 0 < a) (hr : 0 < R) (ht : 0 ≤ t) (v : ℝ) :
    |ratio a (gap R v t) - ratio a (gap R v (-t))| ≤ 2*R*t := by
  let u := gap R v t
  let e := exp (-R*t)
  have he : e ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < e := exp_pos _
  have he' : e^2 ≤ 1 := by nlinarith
  rw [reverse_gap]
  change |ratio a u - ratio a (-e*u)| ≤ _
  have h₁ : ratio a (-e*u) ≤ ratio a u := by
    unfold ratio
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sq_nonneg (u*a))]
  have h₂ : e^2 * ratio a u ≤ ratio a (-e*u) := by
    rw [ratio,ratio,← mul_div_assoc,mul_pow,neg_sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) he') _)
  have h₃ : 1-e^2 ≤ 2*R*t := by
    have he₁ : -R*t+1 ≤ e := add_one_le_exp _
    nlinarith [sq_nonneg (e-1)]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr he') (ratio_bounds a u).2]

def damp (R a v t : ℝ) := pv R t * ratio a (gap R v t)

theorem affine_kernel {R a t : ℝ} (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    √(J R v * J R (v-t)) * (minusSea a (gap R v t)).im = -damp R a v t := by
  rw [imaginary ha,damp]
  by_cases ht : t = 0
  · simp [ht,ratio,gap]
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun w => by
    rw [(x_rate R w).deriv]
    exact positive hr w
  have hn : v ≠ v-t := fun h => ht (by linarith)
  have hu : gap R v t ≠ 0 := sub_ne_zero.mpr (hm.injective.ne hn)
  have he := pullback hr hn
  rw [sub_sub_cancel] at he
  change _ / (2*π*gap R v t) = _ at he
  rw [← he,ratio]
  field_simp
  ring


theorem damp_cont {R a : ℝ} (hr : 0 < R) (ha : 0 < a) (v : ℝ) :
    Continuous (damp R a v) := by
  have he : damp R a v = fun t =>
      -(√(J R v*J R (v-t)) * (-gap R v t / (2*π*(a^2 + gap R v t ^ 2)))) := by
    funext t
    have hh := affine_kernel (t := t) hr ha v
    rw [imaginary ha] at hh
    exact (neg_eq_iff_eq_neg.mp hh.symm)
  rw [he]
  have hj : Continuous (J R) := by unfold J; fun_prop
  have hx : Continuous (gap R v) := by unfold gap x; fun_prop
  exact (Continuous.mul (Continuous.sqrt (continuous_const.mul
    (hj.comp (continuous_const.sub continuous_id)))) (hx.neg.div
      (continuous_const.mul (continuous_const.add (hx.pow 2))) (fun t => by
        change 2*π*(a^2+gap R v t^2) ≠ 0
        positivity))).neg

theorem pv_odd (R t : ℝ) : pv R (-t) = -pv R t := by
  have he (z : ℝ) : atten (-z) = atten z := by
    by_cases h : z = 0
    · simp [h]
    rw [atten_eq (neg_ne_zero.mpr h),atten_eq h,sinh_neg,neg_div_neg_eq]
  simp only [pv,mul_neg,neg_div,he,div_neg]

theorem ratio_limit {R t : ℝ} (hr : 0 < R) (ht : t ≠ 0) (v : ℝ) :
    Tendsto (fun a => ratio a (gap R v t)) (𝓝[>] 0) (𝓝 1) := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun w => by
    rw [(x_rate R w).deriv]
    exact positive hr w
  have hp : gap R v t ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr
    (hm.injective.ne (show v ≠ v-t from fun h => ht (by linarith))))
  have hc : ContinuousAt (fun a : ℝ => ratio a (gap R v t)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow _)) (by simpa using hp)
  simpa [ratio,hp] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem asymmetric_limit {R : ℝ} (hr : 0 < R) (v : ℝ) :
    Tendsto (fun a => ∫ t in (-2:ℝ)..2, damp R a v t) (𝓝[>] 0) (𝓝 0) := by
  let D (a : ℝ) := damp R a v
  have he (a : ℝ) (ha : 0 < a) :
      (∫ t in (-2:ℝ)..2, D a t) = ∫ t in (0:ℝ)..2, D a t + D a (-t) := by
    have hc : Continuous (D a) := damp_cont hr ha v
    have hn : Continuous (fun t => D a (-t)) := hc.comp continuous_neg
    have ht := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2) (D a) 0
    simp only [zero_sub,neg_zero] at ht
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
      ht,add_comm,intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  suffices h : Tendsto (fun a => ∫ t in (0:ℝ)..2, D a t + D a (-t)) (𝓝[>] 0)
      (𝓝 (∫ _ in (0:ℝ)..2, (0:ℝ))) by
    simp only [intervalIntegral.integral_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (he a ha).symm
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => R/π)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hc := damp_cont hr ha v
    exact (hc.add (hc.comp continuous_neg)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at ht
    have hp := ht.1
    change ‖damp R a v t + damp R a v (-t)‖ ≤ _
    rw [damp,damp,pv_odd,neg_mul,← sub_eq_add_neg,← mul_sub,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (ratio_change ha hr hp.le v) (abs_nonneg _)).trans ?_
    have hb := pv_bound R t
    rw [abs_of_pos hp] at hb
    nlinarith [mul_le_mul_of_nonneg_right hb hr.le,show 100/(2*π)*R=50*(R/π) by ring]
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at ht
    simpa only [D,damp,mul_one,pv_odd,add_neg_cancel] using!
      ((ratio_limit hr ht.1.ne' v).const_mul (pv R t)).add
        ((ratio_limit hr (neg_ne_zero.mpr ht.1.ne') v).const_mul (pv R (-t)))


/-- The imaginary vacuum leg with one affine frequency cutoff a.
The minus sign extracts the positive-sign convolution used in seaPulse. -/
def affineSea (R a v : ℝ) := ∫ w in (0:ℝ)..1,
  -(√(J R v * J R w) * (minusSea a (x R v-x R w)).im) * pulse w

theorem affine_vacuum {R v : ℝ} (hr : 0 < R) (hv : v ∈ Ioo (-1:ℝ) 2) :
    Tendsto (fun a => affineSea R a v) (𝓝[>] 0) (𝓝 (principal (pv R) pulse v)) := by
  have hc : Tendsto (fun a => principal (damp R a v) pulse v)
      (𝓝[>] 0) (𝓝 (principal (pv R) pulse v)) := by
    unfold principal
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 100/(2*π))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (centered_meas (damp_cont hr ha v).measurable pulse_cont v).aestronglyMeasurable
    · filter_upwards with a
      filter_upwards with t ht
      have he : centered (damp R a v) pulse v t =
          centered (pv R) pulse v t * ratio a (gap R v t) := by unfold centered damp; ring
      rw [he,norm_mul,Real.norm_eq_abs (ratio _ _),abs_of_nonneg (ratio_bounds a _).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ratio_bounds a _).2).trans
        (centered_bound pulse_control R hv ht)
    · exact intervalIntegrable_const
    · filter_upwards with t _
      by_cases ht : t = 0
      · simp [ht,centered]
      simpa only [centered,damp,mul_one] using!
        (((ratio_limit hr ht v).const_mul (pv R t)).mul_const (pulse (v-t)-pulse v))
  have he := hc.add ((asymmetric_limit hr v).mul_const (pulse v))
  rw [zero_mul,add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hd := damp_cont hr ha v
  have hs (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 := by
    by_cases h : w = 0
    · simp [h,pulse,q]
    exact (support (fun g => hw ⟨lt_of_le_of_ne g.1 (Ne.symm h),g.2⟩)).1
  have hi : Continuous (fun t => damp R a v t * pulse (v-t)) :=
    hd.mul (pulse_cont.comp (continuous_const.sub continuous_id))
  have hj : Continuous (fun t => damp R a v t * pulse v) := hd.mul continuous_const
  change principal (damp R a v) pulse v + _ = _
  unfold principal
  simp only [centered,mul_sub]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,sub_add_cancel,← shift hv _ hs]
  apply intervalIntegral.integral_congr
  intro w _
  have hk := affine_kernel (t := v-w) hr ha v
  simp only [gap,sub_sub_cancel] at hk
  simp only [hk,neg_neg]


end
end FromAxioms.LocalReset
