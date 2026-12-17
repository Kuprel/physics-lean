import FromAxioms.StripKernel

/-!
# Recovering the midpoint from the two edges

Apply Cauchy–Goursat to the extended quotient. The horizontal integrals
decay uniformly as the height of the rectangle increases.
-/
namespace FromAxioms.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

structure Bounded (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  bound : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C

variable {g h : ℝ → ℂ} {F : ℂ → ℂ} {C : ℝ}

theorem Bounded.const (z : ℂ) : Bounded (fun _ => z) :=
  ⟨continuous_const,‖z‖,fun _ => le_rfl⟩

theorem Bounded.sub (a : Bounded g) (b : Bounded h) :
    Bounded (fun t => g t - h t) := by
  obtain ⟨A,hA⟩ := a.bound
  obtain ⟨B,hB⟩ := b.bound
  exact ⟨a.cont.sub b.cont,A+B,fun t => (norm_sub_le _ _).trans (add_le_add (hA t) (hB t))⟩

theorem Bounded.integrable (a : Bounded g) : Integrable (fun t => w t * g t) := by
  obtain ⟨A,hA⟩ := a.bound
  refine (w_int.norm.mul_const A).mono' (w_cont.mul a.cont).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA t) (norm_nonneg _)

def horizontal (F : ℂ → ℂ) (y : ℝ) :=
  ∫ x : ℝ in -(1/2)..1/2, quotient F (x + axis y)

theorem horizontal_bound (b : ∀ z : ℂ, |z.re| ≤ 1/2 → ‖F z‖ ≤ C)
    {y : ℝ} (hy : y ≠ 0) :
    ‖horizontal F y‖ ≤ (C+‖F 0‖) / (|y| * π) := by
  have bd : ‖horizontal F y‖ ≤ (C+‖F 0‖) / (|y| * π) * |(1/2 : ℝ) - -(1/2)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have h : (x:ℂ) + axis y ≠ 0 := fun e => hy (by simpa [axis] using congrArg im e)
    rw [quotient_eq _ h,norm_div]
    refine div_le_div₀ (by have := b 0 (by norm_num); linarith [norm_nonneg (F 0)])
      ((norm_sub_le _ _).trans (add_le_add (b _ ?_) le_rfl)) (by positivity) ?_
    · rw [uIoc_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2)] at hx
      simpa [axis] using (abs_le.mpr (Ioc_subset_Icc_self hx) : |x| ≤ 1/2)
    · simpa [axis,abs_mul,abs_of_pos Real.pi_pos] using pole_bound (x + axis y)
  norm_num at bd
  exact bd

theorem vertical (d : Smooth F)
    (b : ∀ z : ℂ, |z.re| ≤ 1/2 → ‖F z‖ ≤ C)
    (r : Integrable (fun y => quotient F (1/2 + axis y)))
    (l : Integrable (fun y => quotient F (-(1/2) + axis y))) :
    (∫ y, quotient F (1/2 + axis y)) = ∫ y, quotient F (-(1/2) + axis y) := by
  have lim : Tendsto (fun y : ℝ => (C+‖F 0‖) / (y*π)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const Real.pi_pos)
  have up : Tendsto (horizontal F) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa [abs_of_pos hy] using horizontal_bound b hy.ne'
  have lo : Tendsto (fun y => horizontal F (-y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa [abs_of_pos hy] using horizontal_bound b (neg_ne_zero.mpr hy.ne')
  have rv := intervalIntegral_tendsto_integral r tendsto_neg_atTop_atBot
    (tendsto_id (α := ℝ) (x := atTop))
  have lv := intervalIntegral_tendsto_integral l tendsto_neg_atTop_atBot
    (tendsto_id (α := ℝ) (x := atTop))
  have eq := ((lo.sub up).add (rv.const_mul I)).sub (lv.const_mul I)
  have z := tendsto_nhds_unique eq (show Tendsto _ atTop (𝓝 (0:ℂ)) from by
    apply tendsto_const_nhds.congr'
    filter_upwards with y
    symm
    have e := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn (quotient F)
      (-(1/2)+axis (-y)) (1/2+axis y)
      (d.quot.cont.mono (by
        intro z hz
        have h := hz.1
        norm_num [axis,uIcc_of_le] at h
        exact abs_le.mpr h))
      (d.quot.diff.mono (by
        intro z hz
        have h := hz.1
        norm_num [axis,min_def,max_def] at h
        exact abs_lt.mpr h))
    norm_num [axis,smul_eq_mul] at e
    simpa [horizontal,axis] using e)
  simpa [sub_eq_zero,I_ne_zero] using z

/-- The precise numeric normalisation is immaterial to separation. -/
def mass : ℂ := 2 * ∫ y, w y

theorem midpoint (d : Smooth F)
    (b : ∀ z : ℂ, |z.re| ≤ 1/2 → ‖F z‖ ≤ C) :
    (∫ t, w t * F (1/2 + axis t)) + (∫ t, w t * F (-(1/2) + axis t)) =
      mass * F 0 := by
  have r : Bounded (fun t => F (1/2 + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]), C,fun t => b _ (by norm_num [axis])⟩
  have l : Bounded (fun t => F (-(1/2) + axis t)) :=
    ⟨d.cont.comp_continuous (by unfold axis; fun_prop)
      (fun t => by norm_num [closedMiddle,axis]), C,fun t => b _ (by norm_num [axis])⟩
  have er (t : ℝ) : quotient F (1/2 + axis t) =
      w t * F (1/2 + axis t) - w t * F 0 := by
    rw [quotient_eq _ (fun e => by have := congrArg re e; norm_num [axis] at this),
      pole_upper,w,div_eq_inv_mul,mul_sub]
  have el (t : ℝ) : quotient F (-(1/2) + axis t) =
      w t * F 0 - w t * F (-(1/2) + axis t) := by
    rw [quotient_eq _ (fun e => by have := congrArg re e; norm_num [axis] at this),
      pole_lower,w,div_eq_inv_mul,inv_neg]
    ring
  have i := w_int.mul_const (F 0)
  have eq := vertical d b (by simp only [er]; exact r.integrable.sub i)
    (by simp only [el]; exact i.sub l.integrable)
  simp only [er,el,integral_sub r.integrable i,integral_sub i l.integrable,
    integral_mul_const] at eq
  unfold mass
  linear_combination eq

end
end FromAxioms.StripIntegral
