import math.MassContinuous

/-!
# Growth after exponential reweighting above the first mass

Any open half-line containing the first mass has positive measure.
Its damped integral controls the large-time transform from below,
even if the endpoint has weight zero.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassProfile

variable {F L : ℝ → ℝ} {μ : Measure ℝ} {m x t s a b : ℝ}

theorem lower_laplace (r : LaplaceTests.Represents L μ) (p : 0 < μ (Iio b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → exp (b*(1-t))*C ≤ L t := by
  let f (x : ℝ) := exp (-(1:ℝ)*x)
  have i : Integrable f μ := r.finite 1 zero_lt_one
  have w (x : ℝ) : 0 < f x := exp_pos _
  refine ⟨∫ x in Iio b, f x ∂μ,?_,fun t h => ?_⟩
  · refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x =>
      (w x).le) i.integrableOn).mpr ?_
    exact p.trans_le (measure_mono (fun x j => ⟨(w x).ne',j⟩))
  have q := zero_lt_one.trans_le h
  rw [r.value t q,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=Iio b) (r.finite _ q)
    (ae_of_all _ fun x => (exp_pos _).le))
  refine integral_mono_ae (i.integrableOn.const_mul _) (r.finite _ q).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  dsimp only [f]
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonpos_right (mem_Iio.mp hx).le (sub_nonpos.mpr h)]

theorem endpoint_pos (r : LaplaceTests.Represents L μ) (e : m ∈ μ.support)
    (q : 1 ≤ t) : 0 < L t := by
  obtain ⟨C,c,u⟩ := lower_laplace r ((Measure.mem_support_iff_forall _).mp e
    (Iio (m+1)) (gt_mem_nhds (lt_add_one m)))
  exact (mul_pos (exp_pos _) c).trans_le (u _ q)

theorem tilt (r : LaplaceTests.Represents L μ) (e : m ∈ μ.support) (q : m < a) :
    Tendsto (fun t => exp (a*(1-t))/L t) atTop (𝓝 0) := by
  obtain ⟨b,g,h⟩ := exists_between q
  obtain ⟨C,c,u⟩ := lower_laplace r ((Measure.mem_support_iff_forall _).mp e
    (Iio b) (gt_mem_nhds g))
  have v : Tendsto (fun t : ℝ => (a-b)*(1-t)) atTop atBot :=
    Tendsto.const_mul_atBot (f:=fun t : ℝ => 1-t) (sub_pos.mpr h) (by
      simp only [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
  have w := (tendsto_exp_atBot.comp v).div_const C
  rw [zero_div] at w
  refine squeeze_zero' ?_ ?_ w
  · filter_upwards [eventually_ge_atTop 1] with t j using
      div_nonneg (exp_pos _).le (endpoint_pos r e j).le
  filter_upwards [eventually_ge_atTop 1] with t j
  refine (div_le_div_of_nonneg_left (exp_pos _).le (mul_pos (exp_pos _) c) (u t j)).trans_eq ?_
  rw [Function.comp_apply,sub_mul,exp_sub]
  field_simp

end
end Theory.MassUV
