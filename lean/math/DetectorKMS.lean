import math.DetectorSpectrum
import math.SchwartzEdge
import math.StripIntegral
import math.SwitchedDetector

/-!
# The KMS strip and rates of a switched detector

A smooth compact frequency filter lets both operator orderings enter the
bounded strip even if the unfiltered spectrum grows at high frequencies.
The only dynamical input is KMS for these filtered orderings. The Boltzmann
factor follows by identifying the analytic continuation from its first edge.
-/

namespace Theory.DetectorKMS
open MeasureTheory ModularStrip SwitchedDetector Filter Topology
open scoped SchwartzMap FourierTransform
noncomputable section

/-- Angular frequency is positive for excitation. Physical time is βt at
the point it of the unit strip. -/
def wave (β : ℝ) (F g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ w : ℝ, ((g w * F w : ℝ) : ℂ) * Complex.exp (↑(β*w) * edge t)

open scoped ContDiff in
/-- KMS tested after applying the same frequency filter to each ordering. -/
def Filtered (β : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    Boundary (wave β F g) (wave β (fun w => F (-w)) g)

def extend (β : ℝ) (F g : ℝ → ℝ) (z : ℂ) :=
  ∫ w : ℝ, ((g w * F w : ℝ) : ℂ) * Complex.exp (↑(β*w) * z)

variable {β : ℝ} {F g : ℝ → ℝ}

theorem regular (β : ℝ) (hf : Continuous F) (hg : Continuous g)
    (hk : HasCompactSupport g) : Regular (extend β F g) := by
  let B := fun w => |g w| * |F w| * Real.exp |β*w|
  have k : HasCompactSupport (fun x => |g x|) := hk.comp_left (g := abs) (abs_zero)
  have hb : Integrable B :=
    (show Continuous B by unfold B; fun_prop).integrable_of_hasCompactSupport
      ((k.mul_right (f' := fun x => |F x|)).mul_right (f' := fun x => Real.exp |β*x|))
  refine StripIntegral.regular
    (F := fun w z => ((g w * F w : ℝ) : ℂ) * Complex.exp (↑(β*w) * z))
    (by unfold Function.uncurry; fun_prop) (.of_forall fun _ => by fun_prop) hb ?_
  filter_upwards with w z hz
  have hz₀ : 0 ≤ z.re := hz.1
  have hz₁ : z.re ≤ 1 := hz.2
  simp only [B,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,Complex.norm_exp,
    Complex.re_ofReal_mul]
  rw [← abs_mul β w]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self _) hz₀).trans
      (mul_le_of_le_one_right (abs_nonneg _) hz₁))) (by positivity)

theorem balance_iff (β : ℝ) (hf : Continuous F) :
    Filtered β F ↔ ∀ w, F w * Real.exp (β*w) = F (-w) := by
  constructor
  · intro h
    have hc : Continuous fun w => F w * Real.exp (β*w) := by fun_prop
    have hd : Continuous fun w => F (-w) := by fun_prop
    suffices (fun w => F w * Real.exp (β*w)) = (fun w => F (-w)) from congrFun this
    apply (hc.ae_eq_iff_eq volume hd).mp
    apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hd.locallyIntegrable
    intro g hg hk
    obtain ⟨u,hu,l,r⟩ := h g hg hk
    have eq := (regular β hf hg.continuous hk).unique hu (fun t => (l t).symm)
      (right_mem 0)
    rw [r] at eq
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,← integral_complex_ofReal]
    simpa only [extend,wave,edge,Complex.ofReal_zero,zero_mul,add_zero,mul_one,
      mul_zero,Complex.exp_zero,Complex.ofReal_mul,Complex.ofReal_exp,smul_eq_mul,
      mul_assoc] using eq
  · intro h g hg hk
    refine ⟨extend β F g,regular β hf hg.continuous hk,fun _ => rfl,?_⟩
    intro t
    apply integral_congr_ae
    filter_upwards with w
    rw [← h w,mul_add,mul_one,Complex.exp_add]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc]


open Real
open SchwartzEdge (weight wp dominated)

private theorem bound (ω x : ℝ) (n : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    (1+‖ω-2*π*x/T‖)^n ≤ (1+‖ω‖+2*π)^n * weight n x := by
  have a : ‖2*π*x/T‖ ≤ 2*π*‖x‖ := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
      Real.norm_of_nonneg (by linarith : 0 ≤ T)]
    exact div_le_self (by positivity) ht
  have b : 1+‖ω-2*π*x/T‖ ≤ (1+‖ω‖+2*π)*max 1 ‖x‖ := by
    rw [add_mul]
    have k := le_mul_of_one_le_right (by positivity : 0 ≤ 1+‖ω‖) (le_max_left 1 ‖x‖)
    have l := mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (by positivity : 0 ≤ 2*π)
    linarith [norm_sub_le ω (2*π*x/T)]
  refine (pow_le_pow_left₀ (by positivity) b n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖x‖ with h|h
  · rw [max_eq_right h,weight]; exact le_add_of_nonneg_left one_pos.le
  rw [max_eq_left h,one_pow,weight]
  exact le_add_of_nonneg_right (by positivity)

private theorem envelope (ψ : Test) (n : ℕ) (C : ℝ) :
    Integrable (fun x => ‖ψ x‖^2 * (C * weight n x)) := by
  have v : Integrable (fun x => ‖ψ x‖^2 * weight n x) := by
    refine ((dominated ψ n).mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
      (by unfold weight; fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (wp _ _)),sq,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℝ x)
      (mul_nonneg (norm_nonneg _) (wp _ _))
  simp_rw [mul_left_comm _ C _]
  exact v.const_mul C

/-- Any polynomial bound is sufficient for Schwartz switching. -/
theorem limit (χ : Test) (ω : ℝ) {A : ℝ} {n : ℕ} (ha : 0 ≤ A)
    (hf : Continuous F) (h : ∀ w, ‖F w‖ ≤ A * (1+‖w‖)^n) :
    Tendsto (response χ F ω) atTop (𝓝 (mass χ * F ω)) := by
  have hlim : Tendsto (fun T : ℝ => ∫ u, ‖𝓕 χ u‖^2 * F (ω-2*π*u/T))
      atTop (𝓝 (∫ u, ‖𝓕 χ u‖^2 * F ω)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ (envelope (𝓕 χ) n (A*(1+‖ω‖+2*π)^n)) ?_
    · filter_upwards with T
      exact (show Continuous (fun u : ℝ => ‖𝓕 χ u‖^2 * F (ω-2*π*u/T)) by
        fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
      filter_upwards with u
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_assoc A]
      exact mul_le_mul_of_nonneg_left
        ((h _).trans (mul_le_mul_of_nonneg_left (bound ω u n ht) ha)) (sq_nonneg _)
    · filter_upwards with u
      have hs : Tendsto (fun T : ℝ => ω-2*π*u/T) atTop (𝓝 ω) := by
        simpa using (tendsto_const_nhds (x := ω)).sub
          ((tendsto_const_nhds (x := 2*π*u)).div_atTop tendsto_id)
      exact (hf.continuousAt.tendsto.comp hs).const_mul _
  rw [integral_mul_const,SchwartzMap.integral_norm_sq_fourier] at hlim
  exact hlim.congr' ((eventually_gt_atTop (0:ℝ)).mono
    fun _ ht => (rescale χ F ω ht).symm)

/-- The decay channel must have spectral weight at the gap. In particular
the denominator is eventually positive before one forms the ratio. -/
theorem rates {χ : Test} {ω A : ℝ} {n : ℕ} (hc : χ ≠ 0)
    (hk : Filtered β F) (hf : Continuous F) (ha : 0 ≤ A)
    (h : ∀ w, ‖F w‖ ≤ A * (1+‖w‖)^n) (hd : 0 < F (-ω)) :
    (∀ᶠ T in atTop, 0 < response χ F (-ω) T) ∧
    Tendsto (fun T => response χ F ω T / response χ F (-ω) T) atTop
      (𝓝 (exp (-(β*ω)))) := by
  have d := limit χ (-ω) ha hf h
  have hm := positive hc
  have hp := mul_pos hm hd
  refine ⟨d.eventually (lt_mem_nhds hp),?_⟩
  have r := (limit χ ω ha hf h).div d hp.ne'
  rw [mul_div_mul_left _ _ hm.ne',← (balance_iff β hf).mp hk ω] at r
  have u : F ω ≠ 0 := left_ne_zero_of_mul
    (by rw [(balance_iff β hf).mp hk ω]; exact hd.ne' : F ω * exp (β*ω) ≠ 0)
  rwa [exp_neg,← one_div,← mul_div_mul_left _ _ u,mul_one]

/-- The acceleration appears only through the proper-time strip width. -/
theorem accelerated {χ : Test} {E ℏ c a A : ℝ} {n : ℕ} (hχ : χ ≠ 0)
    (hc : 0 < c) (ha : 0 < a) (he : 0 < E) (hh : 0 < ℏ)
    (hk : Filtered (VacuumModes.period (a/c)) F) (hf : Continuous F)
    (hA : 0 ≤ A) (h : ∀ w, ‖F w‖ ≤ A * (1+‖w‖)^n) (hd : 0 < F (-(E/ℏ))) :
    exp (-2*π*c*E/(ℏ*a)) ∈ Set.Ioo (0:ℝ) 1 ∧
    (∀ᶠ T in atTop, 0 < response χ F (-(E/ℏ)) T) ∧
    Tendsto (fun T => response χ F (E/ℏ) T / response χ F (-(E/ℏ)) T)
      atTop (𝓝 (exp (-2*π*c*E/(ℏ*a)))) := by
  have hw : 0 < E/ℏ := div_pos he hh
  have hb : 0 < VacuumModes.period (a/c) := by unfold VacuumModes.period; positivity
  have r := rates (ω := E/ℏ) hχ hk hf hA h hd
  rw [show -2*π*c*E/(ℏ*a) = -(VacuumModes.period (a/c)*(E/ℏ)) by
    unfold VacuumModes.period; field_simp]
  exact ⟨⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb hw))⟩,r⟩

theorem inertial (χ : Test) {ω A : ℝ} {n : ℕ} (hw : 0 < ω) (hf : Continuous F)
    (ha : 0 ≤ A) (h : ∀ w, ‖F w‖ ≤ A * (1+‖w‖)^n)
    (hs : ∀ w > 0, F w = 0) :
    Tendsto (response χ F ω) atTop (𝓝 0) := by
  simpa only [hs ω hw,mul_zero] using limit χ ω ha hf h

open DetectorSpectrum (thermal thermal_continuousAt)

/-- The specific spectrum obtained by integrating the light-cone modes
also fits the continuous-spectrum formulation, including zero frequency. -/
theorem thermal_filter (hb : 0 < β) :
    Continuous (thermal β) ∧ Filtered β (thermal β) := by
  have c : Continuous (thermal β) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst w
      rw [continuousAt_iff_punctured_nhds,show thermal β 0 = β⁻¹ by simp [thermal]]
      have d : HasDerivAt (fun t : ℝ => exp (β*t)) β 0 := by
        simpa using! (Real.hasDerivAt_exp (β*0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul β)
      refine (d.tendsto_slope.inv₀ hb.ne').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [thermal,show x ≠ 0 from hx,slope_def_field]
    exact thermal_continuousAt hb hw
  refine ⟨c,(balance_iff β c).mpr ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have e := exp_pos (β*w)
  have h : exp (β*w)-1 ≠ 0 := sub_ne_zero.mpr (by simpa using mul_ne_zero hb.ne' hw)
  rw [thermal,thermal,ite_eq_right hw,ite_eq_right (neg_ne_zero.mpr hw),mul_neg,exp_neg,
    show (exp (β*w))⁻¹-1 = -(exp (β*w)-1)/exp (β*w) by field_simp; ring]
  field_simp

end
end Theory.DetectorKMS
