import Mathlib
import math.Irreducible

/-!
# Exponential decay and the absence of low frequencies

Use the translation convention exp(iEt). A bounded analytic function on
the upper half-plane that approaches a constant like exp(−my) on the
positive imaginary axis has no frequencies in the open interval (0,m).
Phragmén–Lindelöf propagates the decay. An auxiliary pole below the
real axis controls the far edges of a contour. Fourier inversion then
identifies the test on the spectral measure, including any continuous part.

The detector in `spectral_test` can be used on boundary distributions even
when their analytic wave functions are only bounded away from the boundary.
-/

set_option autoImplicit false

namespace Theory.WilsonFrequency
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology Filter Real FourierTransform SchwartzMap
noncomputable section

/-- The upper half-plane, including the real axis. -/
def upper : Set ℂ := {z | 0 ≤ z.im}

theorem upper_closed : IsClosed upper := isClosed_le continuous_const continuous_im

/-- A rate on the imaginary axis controls the full upper half-plane.
The multiplicative bound can depend on the function. -/
theorem vertical_decay {f : ℂ → ℂ} {A C m : ℝ} (hm : 0 ≤ m)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A)
    (hi : ∀ t : ℝ, 0 ≤ t → ‖f (t * I)‖ ≤ C * Real.exp (-m*t)) :
    ∀ z ∈ upper, ‖f z‖ ≤ max A C * Real.exp (-m*z.im) := by
  let g := fun z : ℂ => exp (-m * z * I) * f z
  have eq (z : ℂ) : ‖g z‖ = Real.exp (m*z.im) * ‖f z‖ := by
    simp [g,norm_exp]
  have diff {s : Set ℂ} (hs : s ⊆ upper) : DiffContOnCl ℂ g s := by
    have d (z : ℂ) (hz : z ∈ upper) : DifferentiableAt ℂ g z :=
      (((differentiableAt_const _).mul differentiableAt_id).mul
        (differentiableAt_const _)).cexp.mul (hd z hz)
    exact ⟨fun z hz => (d z (hs hz)).differentiableWithinAt,
      fun z hz => (d z (closure_minimal hs upper_closed hz)).continuousAt.continuousWithinAt⟩
  have growth {s : Set ℂ} (hs : s ⊆ upper) :
      ∃ c < (2 : ℝ), ∃ B, g =O[Bornology.cobounded ℂ ⊓ 𝓟 s]
        fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨1, by norm_num, m, isBigO_iff.mpr ⟨A, ?_⟩⟩
    rw [eventually_inf_principal]
    filter_upwards with z hz
    rw [eq, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm _ ‖f z‖]
    exact mul_le_mul (hb z (hs hz)) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (im_le_norm z) hm)) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hb z (hs hz)))
  have real (t : ℝ) : ‖g t‖ ≤ max A C := by
    rw [eq, ofReal_im,mul_zero,Real.exp_zero,one_mul]
    exact (hb t (by simp [upper])).trans (le_max_left _ _)
  have imag (t : ℝ) (ht : 0 ≤ t) : ‖g (t * I)‖ ≤ max A C := by
    rw [eq, mul_I_im, ofReal_re]
    calc
      _ ≤ Real.exp (m*t) * (C * Real.exp (-m*t)) :=
          mul_le_mul_of_nonneg_left (hi t ht) (Real.exp_pos _).le
      _ = C := by rw [mul_left_comm,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ _ := le_max_right _ _
  have s₁ : Ioi 0 ×ℂ Ioi 0 ⊆ upper := fun z h => (show 0 < z.im from h.2).le
  have s₂ : Iio 0 ×ℂ Ioi 0 ⊆ upper := fun z h => (show 0 < z.im from h.2).le
  intro z hz
  have h : ‖g z‖ ≤ max A C := by
    rcases le_total 0 z.re with r|r
    · exact PhragmenLindelof.quadrant_I (diff s₁) (growth s₁) (fun t _ => real t) imag r hz
    · exact PhragmenLindelof.quadrant_II (diff s₂) (growth s₂) (fun t _ => real t) imag r hz
  rw [eq,mul_comm] at h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

/-- Cauchy's theorem bounds the bottom by the other three edges. -/
theorem rectangle {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, R ≤ ‖z‖ → ‖f z‖ ≤ C) :
    ‖∫ x : ℝ in -R..R, f x‖ ≤ 4*C*R := by
  have e := integral_boundary_rect_eq_zero_of_differentiableOn f (-↑R) (↑R+↑R*I)
    (fun z hz => (hd z (by
      have hy := hz.2
      simp only [neg_im,ofReal_im,neg_zero,add_im,mul_I_im,ofReal_re,zero_add,
        uIcc_of_le hR.le] at hy
      exact hy.1)).differentiableWithinAt)
  simp only [neg_re,neg_im,add_re,add_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,
    neg_zero,add_zero,zero_add,ofReal_zero,zero_mul,ofReal_neg] at e
  have t : ‖∫ x : ℝ in -R..R, f (x + R*I)‖ ≤ C * |R - -R| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    apply hb
    · simpa [upper] using hR.le
    · simpa using im_le_norm (x + R*I)
  have v (a : ℝ) (ha : |a| = R) :
      ‖I • (∫ y : ℝ in 0..R, f (a + y*I))‖ ≤ C * |R-0| := by
    rw [norm_smul, norm_I,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hR.le] at hy
    apply hb
    · simpa [upper] using hy.1.le
    · simpa [ha] using abs_re_le_norm (a + y*I)
  obtain v₁ := v R (abs_of_pos hR)
  obtain v₂ := v (-R) (by simp [abs_of_pos hR])
  rw [abs_of_nonneg (by linarith : 0 ≤ R - -R)] at t
  rw [sub_zero,abs_of_pos hR] at v₁ v₂
  rw [ofReal_neg] at v₂
  rw [sub_eq_zero,← eq_sub_iff_add_eq,sub_eq_iff_eq_add] at e
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add v₂ v₁)) t).trans ?_)
  exact le_of_eq (by ring)

/-- A pole in the lower half-plane damps the far edges, without
altering the holomorphic domain or increasing the real-axis norm. -/
def damp (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) := f z / (1 - ε * z * I)^2

theorem denominator {ε : ℝ} (he : 0 < ε) {z : ℂ} (hz : z ∈ upper) :
    1 + ε^2 * ‖z‖^2 ≤ ‖1 - ε*z*I‖^2 := by
  change 0 ≤ z.im at hz
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im,
    I_re,I_im,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  nlinarith [mul_nonneg he.le hz]

theorem damp_analytic {ε : ℝ} (he : 0 < ε) {f : ℂ → ℂ}
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z) :
    ∀ z ∈ upper, DifferentiableAt ℂ (damp ε f) z := by
  intro z hz
  have h : (1 - ε*z*I)^2 ≠ (0 : ℂ) := by
    apply norm_pos_iff.mp
    rw [norm_pow]
    exact lt_of_lt_of_le (by positivity) (denominator he hz)
  unfold damp
  exact (hd z hz).div (by fun_prop) h

theorem damp_integrable {ε : ℝ} (he : 0 < ε) {f : ℂ → ℂ}
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hf : Integrable (fun x : ℝ => f x)) :
    Integrable (fun x : ℝ => damp ε f x) := by
  have hc : Continuous (fun x : ℝ => damp ε f x) := continuous_iff_continuousAt.mpr fun x =>
    (damp_analytic he hd x (by simp [upper])).continuousAt.comp continuous_ofReal.continuousAt
  apply hf.norm.mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [damp,norm_div,norm_pow]
  apply div_le_self (norm_nonneg _)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (denominator he (by simp [upper]))

theorem damp_cancel {ε A : ℝ} (he : 0 < ε) {f : ℂ → ℂ}
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A)
    (hf : Integrable (fun x : ℝ => f x)) :
    (∫ x : ℝ, damp ε f x) = 0 := by
  have lim := intervalIntegral_tendsto_integral (damp_integrable he hd hf)
    tendsto_neg_atTop_atBot (tendsto_id (x := (atTop : Filter ℝ)))
  apply tendsto_nhds_unique lim
  apply squeeze_zero_norm' (a := fun R : ℝ => 4*A/ε^2/R)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have h (z : ℂ) (hz : z ∈ upper) (h0 : R ≤ ‖z‖) :
        ‖damp ε f z‖ ≤ A / (ε^2 * R^2) := by
      rw [damp,norm_div,norm_pow]
      refine div_le_div₀ ((norm_nonneg _).trans (hb z hz)) (hb z hz) (by positivity) ?_
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h0 2)
        (sq_nonneg ε)) ((le_add_of_nonneg_left zero_le_one).trans (denominator he hz))
    exact (rectangle hR (damp_analytic he hd) h).trans (le_of_eq (by field_simp))
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- A bounded holomorphic function with integrable real restriction
has vanishing integral on the real axis. -/
theorem upper_cancel {A : ℝ} {f : ℂ → ℂ}
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A)
    (hf : Integrable (fun x : ℝ => f x)) :
    (∫ x : ℝ, f x) = 0 := by
  have lim : Tendsto (fun ε : ℝ => ∫ x : ℝ, damp ε f x) (𝓝[>] 0) (𝓝 (∫ x : ℝ, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖f x‖)
      ?_ ?_ hf.norm (Eventually.of_forall fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact (damp_integrable he hd hf).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      refine Eventually.of_forall fun x => ?_
      rw [damp,norm_div,norm_pow]
      apply div_le_self (norm_nonneg _)
      exact le_trans (le_add_of_nonneg_right (by positivity)) (denominator he (by simp [upper]))
    · have h : ContinuousAt (fun ε : ℝ => damp ε f x) 0 := by
        unfold damp
        fun_prop (disch := norm_num)
      have e : damp 0 f x = f x := by simp [damp]
      rw [← e]
      exact h.continuousWithinAt
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (damp_cancel he hd hb hf).symm

open Metric in
/-- Holomorphy of a parameter integral with a single local majorant.
Only the values on the given neighborhood must be measurable. -/
theorem analytic_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} {z : ℂ} {S : Set ℂ} {B : X → ℝ} (hs : S ∈ 𝓝 z)
    (hm : ∀ w ∈ S, AEStronglyMeasurable (F w) μ)
    (hd : ∀ x, ∀ w ∈ S, DifferentiableAt ℂ (fun u => F u x) w)
    (hi : Integrable B μ) (hb : ∀ x, ∀ w ∈ S, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) z := by
  classical
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hz := mem_of_mem_nhds hs
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
    let q (t : ℂ) (x : X) := if z+t ∈ S then t⁻¹ • (F (z+t) x - F z x) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] 0) (f := q)
      (fun t => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases a : z+t ∈ S
      · simp only [q,ite_eq_left a]
        exact ((hm _ a).sub (hm z hz)).const_smul (t⁻¹ : ℂ)
      · simp only [q,ite_eq_right a]
        exact aestronglyMeasurable_const
    · apply (hd x z hz).hasDerivAt.tendsto_slope_zero.congr'
      have h : Tendsto (fun t => z+t) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0))
      filter_upwards [h hs] with t ht
      exact (ite_eq_left ht).symm
  have hr := half_pos hR
  have cover (w : ℂ) (hw : w ∈ ball z (R/2)) : closedBall w (R/2) ⊆ S := by
    intro u hu
    exact hsub (mem_closedBall.mpr ((dist_triangle u w z).trans
      (by linarith [mem_ball.mp hw,mem_closedBall.mp hu])))
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun w x => deriv (fun u => F u x) w) (ball_mem_nhds z hr)
    (by filter_upwards [hs] with w hw using hm w hw)
    (hi.mono' (hm z hz) (Eventually.of_forall fun x => hb x z hz)) hmeas
    (by
      refine Eventually.of_forall fun x w hw => ?_
      have c : ∀ u ∈ closedBall w (R/2), DifferentiableAt ℂ (fun u => F u x) u :=
        fun u hu => hd x u (cover w hw hu)
      exact norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ⟨fun u hu => (c u (ball_subset_closedBall hu)).differentiableWithinAt,
         fun u hu => (c u (closure_ball_subset_closedBall hu)).continuousAt.continuousWithinAt⟩
        (fun u hu => hb x u (cover w hw (sphere_subset_closedBall hu))))
    (hi.div_const (R/2)) (Eventually.of_forall fun x w hw =>
      (hd x w (cover w hw (mem_closedBall_self hr.le))).hasDerivAt)
  exact d.2.differentiableAt

/-- Frequencies in cycles per unit time. The energy variable is 2πk. -/
def InWindow (m : ℝ) (ψ : 𝓢(ℝ,ℂ)) : Prop :=
  ∀ k : ℝ, ψ k ≠ 0 → 0 < 2*π*k ∧ 2*π*k ≤ m

def integrand (ψ : 𝓢(ℝ,ℂ)) (z : ℂ) (k : ℝ) : ℂ :=
  exp (-((2*π*k : ℝ) : ℂ) * z * I) * ψ k

/-- Entire extension of the Fourier transform of an energy test. -/
def probe (ψ : 𝓢(ℝ,ℂ)) (z : ℂ) := ∫ k : ℝ, integrand ψ z k

theorem probe_eq (ψ : 𝓢(ℝ,ℂ)) (t : ℝ) : probe ψ t = 𝓕 ψ t := by
  rw [probe, SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp [integrand,smul_eq_mul]

theorem integrand_bound {m : ℝ} {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ)
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : z.im ≤ r) (k : ℝ) :
    ‖integrand ψ z k‖ ≤ ‖ψ k‖ * Real.exp (m*r) := by
  by_cases w : ψ k = 0
  · simp [integrand,w]
  rw [integrand,norm_mul,mul_comm,norm_exp,mul_I_re,neg_mul,neg_im,neg_neg]
  simp only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hz (h k w).1.le).trans
      (mul_le_mul_of_nonneg_right (h k w).2 hr))) (norm_nonneg _)

theorem probe_analytic {m : ℝ} {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ) :
    Differentiable ℂ (probe ψ) := by
  intro z
  let r := |z.im|+1
  have a : z.im < r := (le_abs_self _).trans_lt (lt_add_one _)
  refine analytic_integral (F := integrand ψ) (μ := volume)
    (continuous_im.continuousAt.preimage_mem_nhds (gt_mem_nhds a))
    (fun w _ => ?_) (fun k w _ => ?_) (ψ.integrable.norm.mul_const (Real.exp (m*r)))
    (fun k w hw => integrand_bound (r := r) h (show 0 ≤ |z.im|+1 by positivity) (le_of_lt hw) k)
  · exact (show Continuous (integrand ψ w) by unfold integrand; fun_prop).aestronglyMeasurable
  · unfold integrand
    fun_prop

theorem probe_bound {m : ℝ} {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ)
    (z : ℂ) (hz : z ∈ upper) :
    ‖probe ψ z‖ ≤ (∫ k : ℝ, ‖ψ k‖) * Real.exp (m*z.im) := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (ψ.integrable.norm.mul_const _)
    (Eventually.of_forall (integrand_bound h hz le_rfl))

/-- Inverting the time transform with the characteristic-function
convention used by the Wightman translation representation. -/
theorem recover (ψ : 𝓢(ℝ,ℂ)) (E : ℝ) :
    (∫ t : ℝ, 𝓕 ψ t * exp (t * E * I)) = ψ (E/(2*π)) := by
  have e := congrFun (congrArg (fun φ : 𝓢(ℝ,ℂ) => ⇑φ)
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ,ℂ)) ψ)) (E/(2*π))
  simp only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg] at e
  rw [Real.fourier_real_eq_integral_exp_smul] at e
  refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans e
  rw [smul_eq_mul,mul_comm]
  congr 2
  push_cast
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem mean_zero {m : ℝ} {ψ : 𝓢(ℝ,ℂ)} (h : InWindow m ψ) :
    (∫ t : ℝ, 𝓕 ψ t) = 0 := by
  have z : ψ 0 = 0 := by
    by_contra nz
    have a := (h 0 nz).1
    simp at a
  simpa [z] using recover ψ 0

theorem test_integrable (ψ : 𝓢(ℝ,ℂ)) {A : ℝ} {f : ℂ → ℂ}
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A) :
    Integrable (fun t : ℝ => 𝓕 ψ t * f t) := by
  have d : Continuous (fun t : ℝ => f t) := continuous_iff_continuousAt.mpr fun t =>
    (hd t (by simp [upper])).continuousAt.comp continuous_ofReal.continuousAt
  refine ((𝓕 ψ).integrable.norm.mul_const A).mono'
    ((𝓕 ψ).continuous.mul d).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (by simp [upper])) (norm_nonneg _)

/-- Exponential decay towards any constant along the positive imaginary
axis annihilates every smooth test in the corresponding energy interval.
The constant and both prefactors can vary from one function to the next. -/
theorem annihilates {m A C : ℝ} {c : ℂ} {ψ : 𝓢(ℝ,ℂ)} {f : ℂ → ℂ}
    (hm : 0 < m) (h : InWindow m ψ) (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A)
    (hi : ∀ y : ℝ, 0 ≤ y → ‖f (y*I) - c‖ ≤ C * Real.exp (-m*y)) :
    (∫ t : ℝ, 𝓕 ψ t * f t) = 0 := by
  have d (z : ℂ) (hz : z ∈ upper) :
      DifferentiableAt ℂ (fun w => f w - c) z := (hd z hz).sub_const _
  have b (z : ℂ) (hz : z ∈ upper) : ‖f z - c‖ ≤ A + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hb z hz) _)
  let D := max (A+‖c‖) C
  let L := ∫ k : ℝ, ‖ψ k‖
  have v := vertical_decay hm.le d b hi
  have top (z : ℂ) (hz : z ∈ upper) : ‖probe ψ z * (f z - c)‖ ≤ L * D := by
    rw [norm_mul]
    refine (mul_le_mul (probe_bound h z hz) (v z hz) (norm_nonneg _)
      (by exact (norm_nonneg _).trans (probe_bound h z hz))).trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]
  have a := upper_cancel (f := fun z => probe ψ z * (f z - c))
    (fun z hz => (probe_analytic h z).fun_mul (d z hz)) top (by
      simp_rw [probe_eq]
      exact test_integrable (f := fun w => f w - c) ψ d b)
  simp_rw [probe_eq,mul_sub] at a
  rw [integral_sub (test_integrable ψ hd hb) ((𝓕 ψ).integrable.mul_const c),
    integral_mul_const,mean_zero h,zero_mul,sub_zero] at a
  exact a

/-- Pairing the time transform with a characteristic function reads
the same test against the actual spectral measure. -/
theorem spectral_pair (ν : Measure ℝ) [IsFiniteMeasure ν] (ψ : 𝓢(ℝ,ℂ)) :
    (∫ t : ℝ, 𝓕 ψ t * charFun ν t) = ∫ E, ψ (E/(2*π)) ∂ν := by
  let F := fun t E : ℝ => 𝓕 ψ t * exp (t * E * I)
  have i : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine ((𝓕 ψ).integrable.norm.mul_prod (integrable_const (μ := ν) (1:ℝ))).mono'
      (show Continuous (Function.uncurry F) by
        unfold Function.uncurry F
        fun_prop).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp [Function.uncurry,F,norm_exp]
  have e (t : ℝ) : 𝓕 ψ t * charFun ν t = ∫ E, F t E ∂ν := by
    rw [charFun_apply_real,← integral_const_mul]
  simp_rw [e]
  rw [integral_integral_swap i]
  exact integral_congr_ae (ae_of_all _ fun E => recover ψ E)

/-- A single smooth test is strictly positive at every point
of the open spectral interval and zero on its complement. -/
theorem detector {m : ℝ} (hm : 0 < m) :
    ∃ ψ : 𝓢(ℝ,ℂ), InWindow m ψ ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        (∫ E, ψ (E/(2*π)) ∂ν) = 0 ↔ ν (Ioo 0 m) = 0 := by
  let a := m/(2*π)
  have ha : 0 < a := by unfold a; positivity
  let b : ContDiffBump (a/2) := ⟨a/4,a/2,by positivity,by linarith⟩
  let ψ : 𝓢(ℝ,ℂ) := (b.hasCompactSupport.smul_right (f' := fun _ => (1:ℂ))).toSchwartzMap
    (b.contDiff.smul contDiff_const)
  have e (k : ℝ) : ψ k = (b k : ℂ) := by
    change b k • (1:ℂ) = _
    simp
  have w (k : ℝ) : b k ≠ 0 ↔ 2*π*k ∈ Ioo 0 m := by
    have hp : 0 < 2*π := by positivity
    rw [← Function.mem_support,b.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt]
    change - (a/2) < k-a/2 ∧ k-a/2 < a/2 ↔ 0 < 2*π*k ∧ 2*π*k < m
    rw [mul_pos_iff_of_pos_left hp,mul_comm (2*π),← lt_div_iff₀ hp]
    change _ ↔ 0 < k ∧ k < a
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  refine ⟨ψ,fun k hk => ?_,fun ν _ => ?_⟩
  · rw [e,ofReal_ne_zero] at hk
    exact ⟨((w k).mp hk).1,((w k).mp hk).2.le⟩
  · let X := fun E : ℝ => b (E/(2*π))
    have hn : 0 ≤ X := fun _ => b.nonneg
    have i : Integrable X ν := Integrable.of_bound
      (show Continuous X from b.continuous.comp (continuous_id.div_const _)).aestronglyMeasurable 1
      (ae_of_all _ fun E => by rw [Real.norm_of_nonneg (hn E)]; exact b.le_one)
    have s : Function.support X = Ioo 0 m := by
      ext E
      simpa only [Function.mem_support,X,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
        using w (E/(2*π))
    simp_rw [e]
    rw [integral_complex_ofReal,ofReal_eq_zero]
    change (∫ E, X E ∂ν) = 0 ↔ _
    have h := integral_pos_iff_support_of_nonneg hn i
    rw [s,lt_iff_le_and_ne,and_iff_right (integral_nonneg hn),ne_comm,pos_iff_ne_zero] at h
    exact not_iff_not.mp h

/-- One test, chosen once for the whole interval, works simultaneously
for all finite positive measures, including ones with an atom at zero. -/
theorem spectral_test {m : ℝ} (hm : 0 < m) :
    ∃ ψ : 𝓢(ℝ,ℂ), InWindow m ψ ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        (∫ t : ℝ, 𝓕 ψ t * charFun ν t) = 0 ↔ ν (Ioo 0 m) = 0 := by
  obtain ⟨ψ,a,b⟩ := detector hm
  exact ⟨ψ,a,fun ν _ => by rw [spectral_pair,b]⟩

/-- A spectral gap follows from a bounded analytic continuation and a
pointwise imaginary-time estimate. No assumption on the constant is needed. -/
theorem spectral_gap (ν : Measure ℝ) [IsFiniteMeasure ν] {m A C : ℝ} {c : ℂ}
    {f : ℂ → ℂ} (hm : 0 < m) (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ upper, ‖f z‖ ≤ A)
    (hi : ∀ y : ℝ, 0 ≤ y → ‖f (y*I) - c‖ ≤ C * Real.exp (-m*y))
    (hr : ∀ t : ℝ, f t = charFun ν t) : ν (Ioo 0 m) = 0 := by
  obtain ⟨ψ,a,b⟩ := spectral_test hm
  apply (b ν).mp
  simp_rw [← hr]
  exact annihilates hm a hd hb hi

end
end Theory.WilsonFrequency
