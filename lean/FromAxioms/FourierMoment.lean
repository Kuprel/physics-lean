import FromAxioms.ScalarMoments

/-!
# Recovering an absolute moment from a scalar Fourier derivative

If the negative tail has an exponential moment, a finite derivative
of the sine transform suffices. Average over [0,h] before using Fatou.
On the positive half-line the averaged kernel (1-cos(ph))/(p h²)
is nonnegative even though the original difference quotient oscillates.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open MeasureTheory Set Filter Topology Real

def averageSlope (f : ℝ → ℝ) (h : ℝ) := (∫ t in (0:ℝ)..h, f t)/h^2

theorem average_limit {f : ℝ → ℝ} {k : ℝ} (c : Continuous f)
    (z : f 0 = 0) (d : HasDerivAt f k 0) :
    Tendsto (averageSlope f) (𝓝[>] 0) (𝓝 (k/2)) := by
  have a (t : ℝ) : HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have b (t : ℝ) : HasDerivAt (fun x => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  unfold averageSlope
  apply HasDerivAt.lhopital_zero_nhdsGT (.of_forall a) (.of_forall b)
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero (ne_of_gt ht)
  · simpa using (a 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · simpa using (b 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  exact (d.tendsto_slope_zero_right.div_const 2).congr fun t => by
    rw [zero_add,z,sub_zero,smul_eq_mul]
    ring

def averageSin (h p : ℝ) := averageSlope (fun t => sin (p*t)) h

theorem sine_tail {h : ℝ} (hh : 0 < h) (p : ℝ) :
    ‖averageSin h p‖ ≤ averageSin h p + 2*exp (-p) := by
  have e : -averageSin h p ≤ exp (-p) := by
    rcases lt_or_ge 0 p with hp|hp
    · apply le_trans _ (exp_pos _).le
      apply neg_nonpos.mpr
      rw [averageSin,averageSlope,intervalIntegral.integral_comp_mul_left sin hp.ne',
        integral_sin,mul_zero,cos_zero,smul_eq_mul]
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))) (by positivity)
    have b : ‖∫ t in (0:ℝ)..h, sin (p*t)‖ ≤ |p| * h * |h-0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hh.le] at ht
      rw [Real.norm_eq_abs]
      apply abs_sin_le_abs.trans
      rw [abs_mul,abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos hh,abs_of_nonpos hp] at b
    rw [averageSin,averageSlope,← neg_div,div_le_iff₀ (by positivity)]
    exact (neg_le_abs _).trans (b.trans (by
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-p)]) (sq_nonneg _)))
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,le_add_of_nonneg_right (by positivity)⟩

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

def sineTransform (ν : Measure ℝ) (t : ℝ) := ∫ p, sin (p*t) ∂ν

theorem average_sine {h : ℝ} (hh : 0 < h) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (averageSin h) ν ∧
      (∫ p, averageSin h p ∂ν) = averageSlope (sineTransform ν) h := by
  have m : Integrable (fun z : ℝ × ℝ => sin (z.1*z.2)) (ν.prod (volume.restrict (Ioc 0 h))) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  change Integrable (fun p => averageSin h p) ν ∧ _
  simp only [averageSin,averageSlope,intervalIntegral.integral_of_le hh.le,sineTransform]
  refine ⟨m.integral_prod_left.div_const _,?_⟩
  rw [integral_div,integral_integral_swap (f:=fun p t => sin (p*t)) m]

theorem moment_of_fourier (e : Integrable (fun p => exp (-p)) ν)
    {k : ℝ} (d : HasDerivAt (sineTransform ν) k 0) : Integrable (fun p => p) ν := by
  have c : Continuous (sineTransform ν) := by
    refine continuous_of_dominated (F:=fun t p => sin (p*t)) (bound:=fun _ => 1)
      (fun _ => by fun_prop) (fun _ => .of_forall fun p => ?_)
      (integrable_const _) (.of_forall fun _ => by fun_prop)
    rw [Real.norm_eq_abs]
    exact abs_sin_le_one _
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have l : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall pos⟩
  have t := (average_limit c (by simp [sineTransform]) d).comp l
  have h (n) := average_sine (pos n) ν
  have b : Integrable (fun p : ℝ => p/2) ν := by
    refine integrable_of_tendsto (G:=fun n => averageSin (δ n))
      (.of_forall fun p => ?_) (fun n => (h n).1.aestronglyMeasurable) ?_
    · have a : HasDerivAt (fun t => sin (p*t)) p 0 := by
        simpa using! (hasDerivAt_sin _).comp 0 (hasDerivAt_const_mul p)
      exact (average_limit (by fun_prop) (by simp) a).comp l
    apply ne_of_lt
    refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_)
      (ENNReal.ofReal_lt_top (r:=k/2+1 + ∫ p, 2*exp (-p) ∂ν))
    apply Eventually.frequently
    filter_upwards [t.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_enorm (h n).1]
    apply ENNReal.ofReal_le_ofReal
    have a := integral_mono (h n).1.norm ((h n).1.add (e.const_mul 2)) (sine_tail (pos n))
    rw [integral_add' (h n).1 (e.const_mul 2),(h n).2] at a
    exact a.trans (add_le_add_left hn.le _)
  simpa using b.mul_const 2

end
end FromAxioms.CutEntropy
