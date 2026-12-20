import math.KitaevPropagation

/-!
# Spectral averaging and the generator of transport

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Sinc`, `Filter`, `Spectral`, `Generator`, `Moment`, `Centered`, `Excess`, `FilterMap`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band

/-! ### The compact frequency support of a power of sinc -/

open Real

theorem sinc_mul (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero h];field

theorem sinc_base (x : ℝ) : sinc x ^ 2 ≤ 2 * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one,mul_comm _ (x^2),
    ← mul_pow, sinc_mul]
  have h := abs_sinc_le_one x
  have u := abs_sin_le_one x
  nlinarith [sq_abs (sinc x),sq_abs (sin x),abs_nonneg (sinc x),abs_nonneg (sin x)]

theorem sinc_int (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun t : ℝ => sinc t ^ n) volume := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ ?_)
  intro t
  rw [Real.norm_eq_abs, abs_pow]
  apply (pow_le_pow_of_le_one (abs_nonneg _) (abs_sinc_le_one _) hn).trans
  rw [sq_abs]
  exact sinc_base _

theorem sinc_cos_int (n : ℕ) (hn : 2 ≤ n) (w : ℝ) :
    Integrable (fun t : ℝ => cos (w*t) * sinc t ^ n) volume := by
  apply (sinc_int n hn).bdd_mul (c := 1) (by fun_prop)
  exact ae_of_all _ fun _ => abs_cos_le_one _

def dil (a t : ℝ) := a^2 * sinc (a*t)^2

theorem int_dil (a : ℝ) : Integrable (dil a) volume := by
  by_cases h : a = 0
  · unfold dil; simp [h]
  exact ((integrable_comp_mul_left_iff (fun t => sinc t^2) h).2 (sinc_int 2 le_rfl)).const_mul _

theorem eq_dil (a : ℝ) :
    (∫ t, dil a t) = |a| * ∫ t : ℝ, sinc t ^ 2 := by
  unfold dil
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => sinc t ^ 2) a,
    smul_eq_mul]
  by_cases h : a = 0
  · simp [h]
  rw [abs_inv,← sq_abs a]
  field_simp

theorem dil_sin (a t : ℝ) : dil a t * t^2 = sin (a*t)^2 := by
  rw [← sinc_mul (a*t),dil];ring

theorem cos_base (a t : ℝ) :
    cos ((2*a)*t) * sinc t^2 =
      (dil (a+1) t + dil (a-1) t - 2*dil a t)/2 := by
  by_cases h : t=0
  · simp [h,dil];ring
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [div_mul_eq_mul_div,sub_mul,add_mul,dil_sin,dil_sin,mul_assoc (2:ℝ) (dil a t),dil_sin,
    mul_assoc,mul_comm (sinc t ^ 2), ← mul_pow,sinc_mul]
  simp only [sin_sq_eq_half_sub]
  rw [show 2*((a+1)*t)=2*a*t+2*t by ring,show 2*((a-1)*t)=2*a*t-2*t by ring,
    cos_add,cos_sub,mul_assoc (2:ℝ) a]
  ring

theorem band_two (w : ℝ) (h : 2 ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ 2) = 0 := by
  let a := w/2
  have b : |a+1| + |a-1| = 2*|a| := by
    have u : 1 ≤ |a| := by norm_num [a,abs_div];linarith
    rcases le_total 0 a with t|t
    · rw [abs_of_nonneg t] at u
      rw [abs_of_nonneg t,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];ring
    · rw [abs_of_nonpos t] at u
      rw [abs_of_nonpos t,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];ring
  rw [show w=2*a by unfold a;ring]
  simp_rw [cos_base]
  rw [integral_div,integral_sub (f := fun t => dil (a+1) t + dil (a-1) t)
    ((int_dil _).add (int_dil _)) ((int_dil _).const_mul _),
    integral_add (int_dil _) (int_dil _),integral_const_mul,eq_dil,eq_dil,eq_dil,← add_mul,b]
  ring

theorem average (w t : ℝ) :
    (∫ u in Ioc (-1:ℝ) 1, cos ((w+u)*t)) = 2*cos (w*t)*sinc t := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases h : t=0
  · simp [h];norm_num
  rw [intervalIntegral.integral_comp_add_left (fun u => cos (u*t)) w,
    intervalIntegral.integral_comp_mul_right cos h,integral_cos,smul_eq_mul,
    add_mul,add_mul,one_mul,neg_one_mul,← sub_eq_add_neg,sin_add,sin_sub,sinc_of_ne_zero h]
  field_simp
  ring

theorem band (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ n) = 0 := by
  induction n, hn using Nat.le_induction generalizing w with
  | base => exact band_two w (by exact_mod_cast h)
  | succ n hn ih =>
    let μ := volume.restrict (Ioc (-1:ℝ) 1)
    let f (t u : ℝ) := cos ((w+u)*t) * sinc t ^ n
    have hz : Integrable (fun _ : ℝ => (1:ℝ)) μ := by
      exact integrableOn_const (measure_Ioc_lt_top ..).ne
    have hf : Integrable (Function.uncurry f) (volume.prod μ) := by
      apply ((sinc_int n hn).mul_prod hz).bdd_mul (f := fun p : ℝ × ℝ => cos ((w+p.2)*p.1))
        (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _) |>.congr
      exact ae_of_all _ fun p => by simp [f,Function.uncurry]
    have e (t : ℝ) : ∫ u, f t u ∂μ = 2*(cos (w*t)*sinc t^(n+1)) := by
      dsimp only [μ,f]
      rw [integral_mul_const, average,pow_succ];ring
    have v : (∫ u, ∫ t, f t u ∂volume ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      apply ih
      push_cast at h
      have k : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
      have s := abs_sub (w+u) u
      rw [add_sub_cancel_right] at s
      linarith
    rw [← integral_integral_swap hf] at v
    simp_rw [e] at v
    rw [integral_const_mul] at v
    linarith

theorem band_complex (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, sinc t ^ n • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  have v : (∫ t : ℝ, sin (w*t)*sinc t^n) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => sin (w*t) * sinc t^n) volume
    simp only [mul_neg, sin_neg,sinc_neg,neg_mul,integral_neg] at z
    linarith
  have u : Integrable (fun t : ℝ => sin (w*t) * sinc t^n) volume :=
    (sinc_int n hn).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have e (t : ℝ) : sinc t ^ n • Complex.exp (↑(w*t)*Complex.I) =
      ↑(cos (w*t)*sinc t^n) + ↑(sin (w*t)*sinc t^n)*Complex.I := by
    simp only [Complex.real_smul,Complex.exp_mul_I,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  simp_rw [e]
  rw [integral_add (f := fun t => (↑(cos (w*t)*sinc t^n):ℂ))
    (g := fun t => ↑(sin (w*t)*sinc t^n)*Complex.I)
    ((sinc_cos_int n hn w).ofReal (𝕜 := ℂ)) (u.ofReal.mul_const Complex.I),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,band n hn w h,v]
  simp

end Band

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real

/-! ### A normalized band-limited weight with an explicit moment bound -/

def mass := ∫ t : ℝ, sinc t ^ 20

theorem mass_lo : 1/8 ≤ mass := by
  have e : IntegrableOn (fun _ : ℝ => (1/4:ℝ)) (Icc 0 (1/2:ℝ)) volume :=
    continuous_const.integrableOn_Icc
  have h (x : ℝ) (hx : x ∈ Icc 0 (1/2:ℝ)) : 1/4 ≤ sinc x ^ 20 := by
    have u : 23/24 ≤ sinc x := by
      rcases hx.1.eq_or_lt with t|t
      · rw [← t,sinc_zero];norm_num
      rw [sinc_of_ne_zero t.ne',le_div_iff₀ t]
      nlinarith [sin_ge_sub_cube hx.1,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) hx.1]
    exact (show (1/4:ℝ) ≤ (23/24:ℝ)^20 by norm_num).trans (pow_le_pow_left₀ (by norm_num) u _)
  have t := setIntegral_mono_on e (sinc_int 20 (by omega)).integrableOn measurableSet_Icc h
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at t
  unfold mass
  apply le_trans _ (setIntegral_le_integral (sinc_int 20 (by omega))
    (ae_of_all _ fun _ => Even.pow_nonneg (by decide : Even 20) _) (s := Icc 0 (1/2:ℝ)))
  linarith

theorem mass_pos : 0 < mass := lt_of_lt_of_le (by norm_num) mass_lo

def f (t : ℝ) := mass⁻¹ * sinc t ^ 20
theorem f_nn (t : ℝ) : 0 ≤ f t :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (Even.pow_nonneg (by decide : Even 20) _)

theorem f_cont : Continuous f := by unfold f;fun_prop
theorem f_int : Integrable f volume := (sinc_int 20 (by omega)).const_mul _
theorem f_total : (∫ t, f t) = 1 := by
  unfold f
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem f_band {w : ℝ} (h : 20 ≤ |w|) :
    (∫ t : ℝ, f t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  simp only [f,mul_smul]
  rw [integral_smul,band_complex _ (by decide) w (by exact_mod_cast h),smul_zero]

theorem f_moment_bound (t : ℝ) : f t * (max 1 |t|)^17 ≤ 16 * (1+t^2)⁻¹ := by
  have v : |sinc t| * max 1 |t| ≤ 1 := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,mul_comm _ |t|,← abs_mul,sinc_mul]
    exact max_le (abs_sinc_le_one _) (abs_sin_le_one _)
  have u : mass⁻¹ ≤ 8 := by
    rw [inv_le_iff_one_le_mul₀ mass_pos]
    linarith [mass_lo]
  have b : sinc t ^ 20 = |sinc t|^20 := by rw [Even.pow_abs (by decide : Even 20)]
  calc
    _ = mass⁻¹ * (|sinc t| * (max 1 |t|))^17 * |sinc t| * sinc t^2 := by
      rw [f,b,← sq_abs (sinc t)];ring
    _ ≤ 8 * 1^17 * 1 * (2 * (1+t^2)⁻¹) := by
      have := mass_pos
      gcongr
      · exact abs_sinc_le_one _
      · exact sinc_base _
    _ = _ := by ring

def moment (t : ℝ) := f t * (max 1 |t|)^17
theorem moment_nn (t : ℝ) : 0 ≤ moment t :=
  mul_nonneg (f_nn t) (by positivity)
theorem moment_cont : Continuous moment := by unfold moment;have := f_cont;fun_prop
theorem moment_int : Integrable moment volume := by
  apply (integrable_inv_one_add_sq.const_mul (16)).mono' moment_cont.aestronglyMeasurable
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (moment_nn t)];exact f_moment_bound t

theorem moment_bound : (∫ t, moment t) ≤ 64 := by
  apply (integral_mono moment_int (integrable_inv_one_add_sq.const_mul (16))
    f_moment_bound).trans
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith [pi_lt_four]

def timeScale : ℝ := 1024
theorem timeScale_pos : 0 < timeScale := by unfold timeScale;positivity
theorem timeScale_ge : 1 ≤ timeScale := by unfold timeScale;norm_num

def gap : ℝ := 1/512
theorem gap_pos : 0 < gap := by unfold gap;positivity
theorem gap_width : 20 ≤ timeScale*(10*gap) := by norm_num [gap,timeScale]

theorem zero_mean {w : ℝ} (h : 10*gap ≤ |w|) :
    (∫ t : ℝ, f t • Complex.exp (↑(timeScale*t*w)*Complex.I)) = 0 := by
  simp_rw [mul_right_comm timeScale _ w]
  apply f_band
  rw [abs_mul,abs_of_pos timeScale_pos]
  exact gap_width.trans (mul_le_mul_of_nonneg_left h timeScale_pos.le)

theorem moment_one (t : ℝ) : f t*|t| ≤ moment t := by
  have h : 1 ≤ max (1:ℝ) |t| := le_max_left ..
  exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_self_pow₀ h (by decide :
    17 ≠ 0))) (f_nn t)

theorem first_dom (t : ℝ) : f t * |t| ≤ 2*f t + (1/64)*moment t := by
  rcases le_total |t| 2 with h|h
  · linarith [mul_le_mul_of_nonneg_left h (f_nn t),moment_nn t]
  have k : 64*|t| ≤ (max 1 |t|)^17 := by
    rw [pow_succ]
    have b : (64:ℝ) ≤ (max 1 |t|)^16 :=
      (by norm_num : (64:ℝ) ≤ 2^16).trans (pow_le_pow_left₀ (by norm_num) (h.trans (le_max_right ..)) _)
    exact mul_le_mul b (le_max_right ..) (abs_nonneg _) (by positivity)
  rw [moment]
  linarith [f_nn t, mul_le_mul_of_nonneg_left k (f_nn t)]

end Band

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Spectral averaging in finite volume -/

section Linear
variable {A : Type*} [CStarAlgebra A]

def bracketL (u : A) : A →L[ℝ] A where
  toFun x := br u x
  map_add' := br_add u
  map_smul' c x := br_smul u x c
  cont := by unfold br;fun_prop

def involL : A →L[ℝ] A where
  toFun := star
  map_add' := star_add
  map_smul' _ _ := by simp
  cont := continuous_star

def autoL (φ : A ≃⋆ₐ[ℂ] A) : A →L[ℝ] A where
  toFun := φ
  map_add' := map_add φ
  map_smul' c x := by rw [← Complex.coe_smul,map_smul,Complex.coe_smul];rfl
  cont := (StarAlgEquiv.isometry φ).continuous

def Shift.sumL {N : ℕ} (T : Shift N A) : A →L[ℝ] A where
  toFun := T.S
  map_add' := T.S_add
  map_smul' := T.S_real
  cont := by
    unfold Shift.S
    exact continuous_finsetSum _ fun i _ => (StarAlgEquiv.isometry _).continuous

theorem br_int {y : ℝ → A} (g : A) (h : Integrable y volume) :
    br g (∫ t, y t) = ∫ t, br g (y t) := ((bracketL g).integral_comp_comm h).symm

theorem br_interval {y : ℝ → A} (g : A) {a b : ℝ} (h : IntervalIntegrable y volume a b) :
    br g (∫ t in a..b, y t) = ∫ t in a..b, br g (y t) :=
  ((bracketL g).intervalIntegral_comp_comm h).symm

end Linear

section Spectral
variable {A : Type*} [CStarAlgebra A] {H K x : A}

/-- The low-frequency component. -/
def low (H x : A) := ∫ t, f t • evolve H (timeScale*t) x

def window (H x : A) (t : ℝ) := ∫ u in (0:ℝ)..(timeScale*t), evolve H u x

/-- The generator for a change of Hamiltonian with derivative x. -/
def drive (H x : A) := ∫ t, f t • window H x t

theorem evol_int (H x : A) (a b : ℝ) :
    IntervalIntegrable (fun t => evolve H t x) volume a b :=
  (evolve_cont continuous_const continuous_id x).intervalIntegrable _ _

theorem low_int (h : IsSelfAdjoint H) (x : A) :
    Integrable (fun t => f t • evolve H (timeScale*t) x) volume := by
  apply (f_int.mul_const ‖x‖).mono'
    (f_cont.smul (evolve_cont continuous_const (continuous_const.mul continuous_id) x)).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change ‖f t • evolve H (timeScale*t) x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm h]

theorem window_norm (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖window H x t‖ ≤ ‖x‖ * (timeScale*|t|) := by
  simpa only [sub_zero,abs_mul,abs_of_pos timeScale_pos] using!
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := timeScale*t) (f := fun u => evolve H u x)
      (fun _ _ => (evolve_norm h x _).le))

theorem window_cont {ι : Type*} [TopologicalSpace ι] {g : ι → A} {a : ι → ℝ}
    (hg : Continuous g) (ha : Continuous a) (x : A) :
    Continuous fun i => window (g i) x (a i) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun i u => evolve (g i) u x) _ (continuous_const.mul ha)
  exact evolve_cont (hg.comp continuous_fst) continuous_snd x

theorem drive_bound (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖f t • window H x t‖ ≤ ‖x‖ * timeScale * moment t := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
  apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans
  rw [show f t * (‖x‖ * (timeScale*|t|)) = ‖x‖ * timeScale * (f t * |t|) by ring]
  exact mul_le_mul_of_nonneg_left (moment_one _) (mul_nonneg (norm_nonneg _) timeScale_pos.le)

theorem drive_int (h : IsSelfAdjoint H) (x : A) :
    Integrable (fun t => f t • window H x t) volume :=
  (moment_int.const_mul (‖x‖ * timeScale)).mono'
    (f_cont.smul (window_cont continuous_const continuous_id x)).aestronglyMeasurable
    (ae_of_all _ (drive_bound h x))

theorem drive_cont {G : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t)) (x : A) :
    Continuous fun s => drive (G s) x := by
  refine continuous_of_dominated (F := fun s t => f t • window (G s) x t)
    (fun s => (drive_int (h s) x).aestronglyMeasurable)
    (fun s => ae_of_all _ (drive_bound (h s) x))
    (moment_int.const_mul (‖x‖*timeScale)) (ae_of_all _ ?_)
  intro t
  exact continuous_const.smul (window_cont hg continuous_const _)

theorem drive_norm (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * 64 := by
  apply (norm_integral_le_of_norm_le (moment_int.const_mul _)
    (ae_of_all _ (drive_bound h x))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left moment_bound (mul_nonneg (norm_nonneg _) timeScale_pos.le)

theorem low_diff (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A) :
    ‖low H x - low K x‖ ≤ (2 * ‖x‖ * timeScale * 64) * ‖H-K‖ := by
  rw [low,low,← integral_sub (low_int h _) (low_int k _)]
  have a (t : ℝ) :
      ‖f t • evolve H (timeScale*t) x - f t • evolve K (timeScale*t) x‖ ≤
        (2*‖H-K‖*‖x‖*timeScale) * moment t := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (evolve_diff h k x _) (f_nn _)).trans
    rw [abs_mul,abs_of_pos timeScale_pos]
    have := timeScale_pos
    exact (show f t * (2*‖H-K‖*‖x‖*(timeScale*|t|)) =
      (2*‖H-K‖*‖x‖*timeScale) * (f t * |t|) by ring).le.trans
        (mul_le_mul_of_nonneg_left (moment_one _) (by positivity))
  apply (norm_integral_le_of_norm_le (moment_int.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  have := timeScale_pos
  exact (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans_eq (by ring)

theorem window_map (L : A →L[ℝ] A) (H x : A) (t : ℝ) :
    L (window H x t) = ∫ u in 0..timeScale*t, L (evolve H u x) :=
  (L.intervalIntegral_comp_comm (evol_int H x _ _)).symm

theorem drive_map (L : A →L[ℝ] A) (h : IsSelfAdjoint H) (x : A) :
    L (drive H x) = ∫ t, f t • L (window H x t) := by
  rw [drive,← L.integral_comp_comm (drive_int h _)]
  simp only [map_smul]

theorem drive_cov (L : A →L[ℝ] A) (h : IsSelfAdjoint H) {y : A}
    (q : ∀ t, L (evolve H t x) = evolve K t y) : L (drive H x) = drive K y := by
  rw [drive_map L h]
  simp only [window_map,q]
  rfl

theorem low_cov (L : A →L[ℝ] A) (h : IsSelfAdjoint H) {y : A}
    (q : ∀ t, L (evolve H t x) = evolve K t y) : L (low H x) = low K y := by
  rw [low,← L.integral_comp_comm (low_int h _)]
  simp only [map_smul,q,low]

theorem drive_sa (h : IsSelfAdjoint H) (v : IsSelfAdjoint x) : IsSelfAdjoint (drive H x) :=
  (drive_cov involL h (fun t => (evolve_sa v H t).star_eq) : _ = drive H x)

theorem drive_comm (h : IsSelfAdjoint H) {u : A} (hu : Commute u H) (hv : Commute u x) :
    Commute u (drive H x) := by
  have e : (bracketL u) (drive H x) = drive H 0 := drive_cov _ h fun t => by
    change br u (evolve H t x) = _
    rw [br_eq (evolve_comm h hu hv _),evolve,adj_zero]
  apply sub_eq_zero.mp
  change br u _ = _
  exact e.trans (by simp [drive,window,evolve])

theorem low_adj (h : IsSelfAdjoint H) {u : A} (hu : u ∈ unitary A) (x : A) :
    adj u (low H x) = low (adj u H) (adj u x) :=
  (innerAut_apply hu _).symm.trans (low_cov (autoL (innerAut hu)) (x := x) h fun t =>
    (innerAut_apply hu _).trans (adj_evolve hu H x t))

theorem window_identity (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    Complex.I • br H (window H x t) = evolve H (timeScale*t) x - x := by
  rw [window,br_interval _ (evol_int ..),← intervalIntegral.integral_smul]
  have a : Continuous (fun v => Complex.I • br H (evolve H v x)) :=
    continuous_const.smul ((bracketL H).continuous.comp
      (evolve_cont continuous_const continuous_id x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => evolve_deriv h x u)
    (a.intervalIntegrable _ _),evolve_zero]

/-- Exact intertwining identity for the spectral flow. -/
theorem drive_identity (h : IsSelfAdjoint H) (x : A) :
    x + Complex.I • br H (drive H x) = low H x := by
  rw [drive,br_int _ (drive_int h x),← integral_smul]
  have a (t : ℝ) : Complex.I • br H (f t • window H x t) =
      f t • evolve H (timeScale*t) x - f t • x := by
    rw [br_smul,smul_comm,window_identity h,smul_sub]
  simp_rw [a]
  rw [integral_sub (low_int h x) (f_int.smul_const _),integral_smul_const,f_total,
    one_smul,add_sub_cancel,low]

theorem drive_translate {N : ℕ} (T : Shift N A) (h : IsSelfAdjoint H)
    (ht : ∀ i, T.t i H = H) (x : A) :
    T.S (drive H x) = drive H (T.S x) := by
  apply drive_cov T.sumL h
  intro t
  change T.S (evolve H t x) = _
  have a (i : ℤ) : T.t i (wave H t) = wave H t := by rw [wave_map,ht]
  rw [evolve,adj,T.S_mul _ _ (by intro i; rw [map_star,a]),
    T.mul_S _ _ (by intro i; rw [star_star,a])]
  rfl

theorem low_translate {N : ℕ} (T : Shift N A) (h : IsSelfAdjoint H)
    (ht : ∀ i, T.t i H = H) (x : A) :
    T.S (low H x) = low H (T.S x) := by
  apply low_cov T.sumL h
  intro t
  change T.S (evolve H t x) = _
  have a (i : ℤ) : T.t i (wave H t) = wave H t := by rw [wave_map,ht]
  rw [evolve,adj,T.S_mul _ _ (by intro i; rw [map_star,a]),
    T.mul_S _ _ (by intro i; rw [star_star,a])]
  rfl

theorem low_sa (h : IsSelfAdjoint H) (v : IsSelfAdjoint x) : IsSelfAdjoint (low H x) :=
  (low_cov involL h (fun t => (evolve_sa v H t).star_eq) : _ = low H x)

theorem low_norm (h : IsSelfAdjoint H) (x : A) : ‖low H x‖ ≤ ‖x‖ := by
  have a (t : ℝ) : ‖f t • evolve H (timeScale*t) x‖ ≤ f t*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm h]
  apply (norm_integral_le_of_norm_le (f_int.mul_const _) (ae_of_all _ a)).trans
  rw [integral_mul_const,f_total,one_mul]

theorem low_cont {G : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t)) (x : A) :
    Continuous fun s => low (G s) x := by
  refine continuous_of_dominated (F := fun s t => f t • evolve (G s) (timeScale*t) x)
    (fun s => (low_int (h s) x).aestronglyMeasurable)
    (fun s => ae_of_all _ ?_)
    (f_int.mul_const ‖x‖) (ae_of_all _ ?_)
  · intro t;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm (h _)]
  · intro t;exact continuous_const.smul (evolve_cont hg continuous_const _)

theorem drive_tight (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * 3 := by
  have a (t : ℝ) : ‖f t • window H x t‖ ≤
      ‖x‖ * timeScale * (2*f t + (1/64)*moment t) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans
    rw [show f t * (‖x‖ * (timeScale*|t|)) = ‖x‖ * timeScale * (f t * |t|) by ring]
    exact mul_le_mul_of_nonneg_left (first_dom _) (mul_nonneg (norm_nonneg _) timeScale_pos.le)
  have t := f_int.const_mul 2
  have k := moment_int.const_mul (1/64)
  apply (norm_integral_le_of_norm_le ((t.add k).const_mul _) (ae_of_all _ a)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add t k,integral_const_mul,integral_const_mul,f_total]
  exact mul_le_mul_of_nonneg_left (by linarith [moment_bound])
    (mul_nonneg (norm_nonneg _) timeScale_pos.le)

end Spectral

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Volume-independent bounds on the generator of transport -/

set_option exponentiation.threshold 2048
namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {i : ℤ} {g : Register N}

def density (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (V N)
def generator (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (totalV N)

theorem generator_sum (hN : 2 < N) (s : ℝ) :
    generator N s = (shift N).S (density N s) :=
  (drive_translate _ (Hself hN s) (fun _ => Shift.t_S ..) _).symm

theorem generator_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (generator N s) :=
  drive_sa (Hself hN _) vself

theorem generator_cont (hN : 2 < N) : Continuous (generator N) :=
  drive_cont continuous_H (Hself hN) _

theorem generator_t (hN : 2 < N) (s : ℝ) (j : ℤ) :
    (shift N).t j (generator N s) = generator N s := by rw [generator_sum hN, Shift.t_S]

theorem density_even (hN : 2 < N) (s : ℝ) : EvenOp (density N s) :=
  drive_comm (Hself hN _) (PiH hN s) PiV

theorem generator_even (hN : 2 < N) (s : ℝ) : EvenOp (generator N s) := by
  rw [generator_sum hN, Shift.S]
  apply Commute.sum_right
  exact fun j _ => (density_even hN s).shift j

theorem interval_length {u t : ℝ} (hu : u ∈ Ι 0 (timeScale*t)) : |u| ≤ timeScale * |t| := by
  rw [← abs_of_pos timeScale_pos,← abs_mul]
  rcases mem_uIoc.mp hu with h|h
  · rw [abs_of_pos h.1,abs_of_pos (h.1.trans_le h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2,abs_of_neg (h.1.trans_le h.2)]
    linarith

instance inside_closed (N : ℕ) [NeZero N] (m : ℕ) :
    IsClosed (insideSpace N m : Set (Register N)) :=
  (insideSpace N m).closed_of_finiteDimensional

theorem tail_int (m : ℕ) {y : ℝ → Register N} (h : Integrable y volume)
    {g : ℝ → ℝ} (a : Integrable g volume) (k : ∀ t, tail m (y t) ≤ g t) :
    tail m (∫ t, y t) ≤ ∫ t, g t := by
  rw [tail, ← (insideSpace N m).mkQL.integral_comp_comm h]
  exact norm_integral_le_of_norm_le a (ae_of_all _ k)

theorem tail_interval (m : ℕ) {y : ℝ → Register N} {a b C : ℝ}
    (h : IntervalIntegrable y volume a b) (k : ∀ t ∈ Ι a b, tail m (y t) ≤ C) :
    tail m (∫ t in a..b, y t) ≤ C*|b-a| := by
  rw [tail, ← (insideSpace N m).mkQL.intervalIntegral_comp_comm h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const k

theorem tail_smul {x : Register N} {b : ℝ} (h : 0 ≤ b) (m : ℕ) :
    tail m (b • x) = b * tail m x := by
  rw [tail, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h, tail]

theorem wave_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {u t : ℝ} (ht : |u| ≤ timeScale*|t|) :
    tail m (evolve (H N s) u (V N)) ≤
      (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * (max 1 |t|)^16 := by
  have v := timeScale_pos
  have k := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) |t|) v.le
  have l := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) |t|) v.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (physical_tail hN hs m (ht.trans k) (by
    rw [mul_one] at l;exact (by norm_num [timeScale] : 8 ≤ timeScale).trans l)).trans_eq
  rw [mul_assoc (10:ℝ), ← mul_pow, mul_assoc]

theorem window_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) (t : ℝ) :
    tail m (window (H N s) (V N) t) ≤
      (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * timeScale * (max 1 |t|)^17 := by
  apply (tail_interval m (evol_int _ _ 0 (timeScale*t)) (fun u hu =>
    wave_tail hN hs m (interval_length hu))).trans
  rw [sub_zero, abs_mul, abs_of_pos timeScale_pos]
  have := timeScale_pos
  calc
    _ ≤ _ * (timeScale * max 1 |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) this.le)
          (by positivity)
    _ = _ := by ring

/-- One spatial length for the filtered interaction. -/
def span : ℕ := 2^17
theorem span_pos : 0 < span := by unfold span;positivity

theorem length_scale (m : ℕ) :
    (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * 64 ≤
      (1/100:ℝ)*((span:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [span,timeScale]) (by positivity)

theorem density_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (density N s) ≤ (timeScale/100) * ((span:ℝ)/((m:ℝ)+1))^16 := by
  let a := 10*(32*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • window (H N s) (V N) t) ≤ a*timeScale*moment t := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (window_tail hN hs m t) (f_nn t)).trans_eq
      (by unfold a moment;ring)
  apply (tail_int m (drive_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (length_scale m) v.le).trans_eq (by ring)

theorem low_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (low (H N s) (V N)) ≤ (1/100:ℝ)*((span:ℝ)/((m:ℝ)+1))^16 := by
  let a := 10*(32*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) (V N)) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := wave_tail hN hs m (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans (length_scale m)

theorem density_norm (hN : 2 < N) (s : ℝ) : ‖density N s‖ ≤ 9/2*timeScale := by
  apply (drive_tight (Hself hN _) _).trans
  linarith [mul_le_mul_of_nonneg_right (nV (N:=N)) timeScale_pos.le,timeScale_pos]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real

/-! ### Explicit bounds on the sinc kernel -/


theorem mass_better : 4/5 ≤ mass := by
  let d (x : ℝ) := (1-5/3*x^2)^2
  let F (x : ℝ) := x-10/9*x^3+5/9*x^5
  have der (x : ℝ) : HasDerivAt F (d x) x := by
    unfold F d
    convert ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).const_mul (10/9:ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul (5/9:ℝ)) using 1 <;> first | rfl | norm_num; ring
  have e : Continuous d := by unfold d;fun_prop
  have t : (∫ x : ℝ in Ioc (-(3/4)) (3/4), d x) = F (3/4) - F (-(3/4)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : -(3/4:ℝ) ≤ 3/4)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (e.intervalIntegrable _ _)
  have low (x : ℝ) (hx : x ∈ Ioc (-(3/4)) (3/4)) :
      d x ≤ sinc x ^ 20 := by
    have b : |x| ≤ 3/4 := abs_le.mpr ⟨hx.1.le,hx.2⟩
    have q : x^2 ≤ (3/4:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
    have u : 1-x^2/6 ≤ sinc x := by
      have e : sinc |x| = sinc x := by
        rcases le_total 0 x with g|g
        · rw [abs_of_nonneg g]
        · rw [abs_of_nonpos g,sinc_neg]
      rw [← e]
      rcases (abs_nonneg x).eq_or_lt with h|h
      · rw [← h, sinc_zero];nlinarith
      rw [sinc_of_ne_zero h.ne', le_div_iff₀ h]
      have g := sin_ge_sub_cube h.le
      rw [pow_succ, sq_abs] at g
      linarith
    have h := one_add_mul_le_pow (a:=-x^2/6) (by linarith) 10
    norm_num at h
    rw [show (20:ℕ) = 10*2 by rfl, pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    exact (show 1-5/3*x^2 ≤ (1-x^2/6)^10 by
      rw [show 1-x^2/6=1+ -x^2/6 by ring];linarith).trans
      (pow_le_pow_left₀ (by linarith) u 10)
  apply le_trans _ (setIntegral_le_integral (sinc_int 20 (by omega))
    (ae_of_all _ fun _ => Even.pow_nonneg (by decide : Even 20) _)
    (s := Ioc (-(3/4:ℝ)) (3/4)))
  apply le_trans _ (setIntegral_mono_on (e.integrableOn_Ioc ..) (sinc_int 20 (by omega)).integrableOn
    measurableSet_Ioc low)
  rw [t]
  norm_num [F]

theorem moment_dom (t : ℝ) : f t * (max 1 |t|)^17 ≤ 5/2 * (1+t^2)⁻¹ := by
  have v : |sinc t| * max 1 |t| ≤ 1 := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,mul_comm _ |t|,← abs_mul,sinc_mul]
    exact max_le (abs_sinc_le_one _) (abs_sin_le_one _)
  have u : mass⁻¹ ≤ 5/4 := by
    rw [inv_le_iff_one_le_mul₀ mass_pos]
    linarith [mass_better]
  have b : sinc t ^ 20 = |sinc t|^20 := by rw [Even.pow_abs (by decide : Even 20)]
  calc
    _ = mass⁻¹ * (|sinc t| * (max 1 |t|))^17 * |sinc t| * sinc t^2 := by
      rw [f,b,← sq_abs (sinc t)];ring
    _ ≤ 5/4 * 1^17 * 1 * (2 * (1+t^2)⁻¹) := by
      have := mass_pos
      gcongr
      · exact abs_sinc_le_one _
      · exact sinc_base _
    _ = _ := by ring


theorem moment_sharp : (∫ t, moment t) ≤ 8 := by
  apply (integral_mono moment_int (integrable_inv_one_add_sq.const_mul (5/2))
    moment_dom).trans
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith [pi_lt_d2]

theorem sinc_poly {t : ℝ} (h : t ∈ Ioc 0 1) :
    |t| * sinc t^20 ≤ t*(1-3/20*t^2)^20 := by
  have p := h.1
  have q := h.2
  have r := sin_bound (show |t| ≤ 1 by rw [abs_of_pos p];exact q)
  rw [abs_of_pos p] at r ⊢
  apply mul_le_mul_of_nonneg_left _ p.le
  have l : 0 ≤ sinc t := by
    rw [sinc_of_ne_zero p.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le
  apply pow_le_pow_left₀ l
  rw [sinc_of_ne_zero p.ne',div_le_iff₀ p]
  have b : t^5 ≤ t^3 := pow_le_pow_of_le_one p.le q (by decide)
  linarith [(abs_le.mp r).2,show 0 ≤ t^3 by positivity]

theorem sinc_local_integral :
    (∫ t in Ioc (0:ℝ) 1, |t| * sinc t^20) ≤ 10/63 := by
  let G (t : ℝ) := -(10/63)*(1-3/20*t^2)^21
  let g (t : ℝ) := t*(1-3/20*t^2)^20
  have k : Continuous g := by unfold g; fun_prop
  have v : Continuous (fun t : ℝ => |t| * sinc t^20) := by fun_prop
  have a (x : ℝ) : HasDerivAt G (g x) x := by
    unfold G g
    have z := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).const_mul (3/20:ℝ))
    convert (z.pow 21).const_mul (-(10/63):ℝ) using 1 <;> first | rfl | norm_num; ring
  apply (setIntegral_mono_on (v.integrableOn_Ioc ..) (k.integrableOn_Ioc ..)
    measurableSet_Ioc (fun _ h => sinc_poly h)).trans
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => a x) (k.intervalIntegrable _ _)]
  norm_num [G]

theorem sinc_first_int : Integrable (fun t : ℝ => |t| * sinc t^20) volume := by
  have c : Continuous (fun t : ℝ => |t| * sinc t^20) := by fun_prop
  apply (moment_int.const_mul mass).mono' c.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have k := mul_le_mul_of_nonneg_left (moment_one t) mass_pos.le
  rw [f,← mul_assoc,← mul_assoc,mul_inv_cancel₀ mass_pos.ne',one_mul,mul_comm _ |t|] at k
  exact k

theorem sinc_outer_integral :
    (∫ t in Ioi (1:ℝ), |t| * sinc t^20) ≤ 1/18 := by
  have k : IntegrableOn (fun t : ℝ => t^(-19:ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have e (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : |t| * sinc t^20 ≤ t^(-19:ℝ) := by
    have p : 0 < t := zero_lt_one.trans ht
    rw [abs_of_pos p,sinc_of_ne_zero p.ne',div_pow,
      show (-19:ℝ)=-(↑(19:ℕ):ℝ) by norm_num,rpow_neg p.le,rpow_natCast]
    have a : sin t^20 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 20)]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a (by positivity)) p.le).trans_eq
      (by field_simp)
  apply (setIntegral_mono_on sinc_first_int.integrableOn k measurableSet_Ioi e).trans
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

theorem mean_time : (∫ t : ℝ, f t * |t|) ≤ 11/20 := by
  let g (t : ℝ) := |t| * sinc t^20
  have de : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge h.2) k
  have e := setIntegral_union de measurableSet_Ioi sinc_first_int.integrableOn sinc_first_int.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at e
  have b : (∫ t : ℝ in Ioi 0, g t) ≤ 10/63 + 1/18 :=
    e.le.trans (add_le_add sinc_local_integral sinc_outer_integral)
  have z := integral_comp_neg_Iic 0 g
  simp only [g,sinc_neg,abs_neg,neg_zero] at z
  have w := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic sinc_first_int
  rw [compl_Iic,z] at w
  have bound : (∫ t : ℝ, g t) ≤ 3/7 := by
    dsimp [g] at b ⊢
    linarith
  have tf (x : ℝ) : f x * |x| = mass⁻¹ * g x := by unfold f g;ring
  simp_rw [tf]
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ mass_pos]
  linarith [mass_better]

end Band
open Band

section Sharper
variable {A : Type*} [CStarAlgebra A] {H : A}

theorem drive_first (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * (11/20) := by
  have k : Integrable (fun t : ℝ => f t * |t|) volume := by
    apply moment_int.mono' (f_cont.mul continuous_id.abs).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      change ‖f t * |t|‖ ≤ moment t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (abs_nonneg _))]
      exact moment_one t
  have a (t : ℝ) : ‖f t • window H x t‖ ≤ ‖x‖ * timeScale * (f t * |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans_eq
    ring
  apply (norm_integral_le_of_norm_le (k.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left mean_time (mul_nonneg (norm_nonneg _) timeScale_pos.le)

end Sharper

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


/-! ### Removing the commuting part of the transport generator -/

section
variable {A : Type*} [CStarAlgebra A] {H x : A}

theorem drive_add (h : IsSelfAdjoint H) (x y : A) :
    drive H (x+y) = drive H x + drive H y := by
  have k (t : ℝ) : window H (x+y) t = window H x t + window H y t := by
    simp only [window,evolve,adj_add]
    exact intervalIntegral.integral_add (evol_int _ _ _ _) (evol_int _ _ _ _)
  simp only [drive,k,smul_add]
  exact integral_add (drive_int h x) (drive_int h y)

theorem drive_real (H x : A) (b : ℝ) : drive H (b • x) = b • drive H x := by
  have k (t : ℝ) : f t • window H (b • x) t = b • f t • window H x t := by
    simp only [window,evolve,adj_smul,intervalIntegral.integral_smul]
    rw [smul_comm]
  simp only [drive,k,integral_smul]

theorem drive_zero_comm (h : IsSelfAdjoint H) (c : Commute x H) : drive H x = 0 := by
  have e (t : ℝ) : evolve H t x = x :=
    adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h]; exact wave_comm c _)
  have v : (∫ t : ℝ, f t * (timeScale*t)) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => f t * (timeScale*t)) volume
    simp only [f,mul_neg, Real.sinc_neg,integral_neg] at z
    unfold f
    linarith
  simp only [drive,window,e,intervalIntegral.integral_const,sub_zero,smul_smul,
    integral_smul_const,v,zero_smul]

end

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

/-- The centered perturbation is half a reflection. -/
def residual (N : ℕ) [NeZero N] := V N - (2:ℝ) • h N 0

theorem residual_norm (hN : 2 < N) : ‖residual N‖ ≤ 1/2 := by
  let a := 1-(p N).e 0
  let b := 1-(q N).e 1
  have pa : IsStarProjection a := ((p N).proj _).one_sub
  have pb : IsStarProjection b := ((q N).proj _).one_sub
  have ab : Commute a b := cmp hN
  have v : Commute a (1-b) := (Commute.one_right _).sub_right ab
  have w : Commute (1-a) b := (Commute.one_left _).sub_left ab
  have q : Commute (1-b) (1-a) := (Commute.one_right _).sub_right v.symm
  have r : a*(1-b)*((1-a)*b) = 0 := by
    rw [← mul_assoc, mul_assoc a (1-b),q.eq,
      ← mul_assoc a, mul_sub a, mul_one,pm pa,sub_self,zero_mul,zero_mul]
  have t := (pa.mul pb.one_sub v).add
    (pa.one_sub.mul pb w) r
  have z : residual N = a*(1-b)+(1-a)*b-(1/2:ℝ) • (1:Register N) := by
    rw [mul_sub a 1 b,sub_mul 1 a b,mul_one,one_mul,residual,h_0,V,two_smul]
    unfold a b
    abel
  rw [z]
  exact centered t

theorem residual_off : Off 0 2 (residual N) := fun i g hg h =>
  (offV i g hg h).sub_right ((offh _ i g hg h).smul_right _)

theorem residual_even : EvenOp (residual N) :=
  (show Commute _ _ from PiV).sub_right ((show Commute _ _ from Ph _).smul_right _)

theorem residual_sa (hN : 2 < N) : IsSelfAdjoint (residual N) :=
  Vself.sub ((IsSelfAdjoint.all _).smul (hself hN 0))

def reduced (N : ℕ) [NeZero N] (s : ℝ) :=
  (1+2*s)⁻¹ • drive (H N s) (residual N)

theorem reduced_sum (hN : 2 < N) (hs : 0 ≤ s) :
    generator N s = (shift N).S (reduced N s) := by
  let Y := (-2:ℝ) • H N s + (s^2*N) • (1:Register N)
  have cy : Commute Y (H N s) :=
    ((Commute.refl _).smul_left _).add_left ((Commute.one_left _).smul_left _)
  have e : (shift N).S (residual N) = (1+2*s) • totalV N + Y := by
    rw [residual,Shift.S_sub,Shift.S_real,show (shift N).S (V N)=totalV N from rfl,
      show (shift N).S (h N 0) = H N 0 from rfl]
    unfold Y
    rw [H_form s]
    module
  rw [reduced,Shift.S_real,drive_translate _ (Hself hN _) (fun _ => Shift.t_S ..),e,
    drive_add (Hself hN _),drive_zero_comm (Hself hN _) cy,add_zero,drive_real,
    inv_smul_smul₀ (by positivity : (1+2*s) ≠ 0)]
  rfl

theorem reduced_even (hN : 2 < N) (s : ℝ) : EvenOp (reduced N s) :=
  (drive_comm (Hself hN _) (PiH hN s) residual_even).smul_right _

theorem reduced_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (reduced N s) :=
  (IsSelfAdjoint.all _).smul (drive_sa (Hself hN _) (residual_sa hN))

theorem reduced_norm (hN : 2 < N) (hs : 0 ≤ s) : ‖reduced N s‖ ≤ 11/40*timeScale := by
  rw [reduced,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (drive_first (Hself hN _) _).trans
  linarith [mul_le_mul_of_nonneg_right (residual_norm hN) timeScale_pos.le]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real


/-! ### How much time lies beyond a prescribed propagation distance -/

theorem no_drop {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x) (f0 : F 0 = 0)
    (dn : ∀ x, 0 ≤ x → 0 ≤ D x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
  have e : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).hasDerivWithinAt)
    intro t ht
    exact dn t (interior_subset ht)
  rw [← f0]
  exact e (by simp) hx hx

theorem cos_upper_four (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => 1-t^2/2+t^4/24-cos t)
    (D:=fun t => sin t-(t-t^3/6)) _ (by norm_num)
    (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (((hasDerivAt_const t (1:ℝ)).sub ((a.pow 2).div_const (2:ℝ))).add
    ((a.pow 4).div_const (24:ℝ))).sub (hasDerivAt_cos _) using 1 <;> first | rfl | norm_num;ring

theorem sin_upper_five (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => t-t^3/6+t^5/120-sin t)
    (D:=fun t => 1-t^2/2+t^4/24-cos t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_upper_four t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert ((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub (hasDerivAt_sin _) using 1 <;> first | rfl | norm_num;ring

def major (t : ℝ) := 1-29/200*t^2

theorem sinc_major {t : ℝ} (p : 0 < t) (q : t ≤ 3/2) :
    0 ≤ sinc t ∧ sinc t ≤ major t := by
  rw [sinc_of_ne_zero p.ne']
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le,?_⟩
  rw [div_le_iff₀ p,major]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) (pow_nonneg p.le 3)
  linarith [sin_upper_five t p.le,show 0 ≤ t^3 by positivity]

def remain (a t : ℝ) := max 0 (|t| - a)
def raw (a t : ℝ) := remain a t * sinc t^20

theorem remain_nn (a t : ℝ) : 0 ≤ remain a t := le_max_left ..
theorem remain_le {a : ℝ} (h : 0 ≤ a) (t : ℝ) : remain a t ≤ |t| :=
  max_le (abs_nonneg _) (sub_le_self _ h)
theorem raw_cont (a : ℝ) : Continuous (raw a) := by unfold raw remain; fun_prop
theorem raw_int {a : ℝ} (h : 0 ≤ a) : Integrable (raw a) volume := by
  apply sinc_first_int.mono' (raw_cont a).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have := remain_nn a x
  rw [raw,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (remain_le h x) (by positivity)

-- A cubic in t which touches t-a at the chosen positive b.
def cubic (a b t : ℝ) := (1-3*a/(2*b))*t + a/(2*b^3)*t^3

theorem cubic_over {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) :
    t-a ≤ cubic a b t := by
  have k : 0 ≤ a*(t-b)^2*(t+2*b) := by positivity
  rw [← sub_nonneg,cubic]
  field_simp
  linarith

def primitive (a b t : ℝ) :=
  -((1-3*a/(2*b))*100/609*major t^21 +
    a/(2*b^3)*(200/29)*(100/609*major t^21-50/319*major t^22))

theorem derivative_primitive (a b t : ℝ) :
    HasDerivAt (primitive a b) (cubic a b t * major t^20) t := by
  have v : HasDerivAt major (-(29/100)*t) t := by
    unfold major
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).const_mul (29/200:ℝ))
      using 1 <;> first | rfl | norm_num;ring
  let u := (v.pow 21).const_mul ((1-3*a/(2*b))*100/609)
  let y := (v.pow 21).const_mul (100/609:ℝ)
  let z := (v.pow 22).const_mul (50/319:ℝ)
  have g := (u.add ((y.sub z).const_mul (a/(2*b^3)*(200/29)))).neg
  convert g using 1 <;> try rfl
  unfold cubic
  norm_num
  rw [show major t ^ 21 = major t ^ 20 * (1-29/200*t^2) by rw [pow_succ];rfl]
  ring

theorem tail_inner {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) :
    (∫ t in Ioc a (3/2:ℝ), raw a t) ≤ primitive a b (3/2) - primitive a b a := by
  let f := fun t => cubic a b t * major t^20
  have c : Continuous f := by unfold f cubic major;fun_prop
  have m (t : ℝ) (ht : t ∈ Ioc a (3/2:ℝ)) : raw a t ≤ f t := by
    have p := lt_of_le_of_lt ha ht.1
    have v := sinc_major p ht.2
    rw [raw,remain,abs_of_pos p,max_eq_right (sub_nonneg.mpr ht.1.le)]
    have w := cubic_over ha hb p.le
    exact mul_le_mul w (pow_le_pow_left₀ v.1 v.2 _) (by positivity)
      ((sub_nonneg.mpr ht.1.le).trans w)
  apply (setIntegral_mono_on (raw_int ha).integrableOn (c.integrableOn_Ioc ..)
    measurableSet_Ioc m).trans_eq
  rw [← intervalIntegral.integral_of_le hu]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative_primitive a b x) (c.intervalIntegrable _ _)

theorem raw_outer {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioi (3/2:ℝ), raw a t) ≤ (2/3:ℝ)^18/18 := by
  have k : IntegrableOn (fun t : ℝ => t^(-19:ℝ)) (Ioi (3/2)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have e (t : ℝ) (ht : t ∈ Ioi (3/2:ℝ)) : raw a t ≤ t^(-19:ℝ) := by
    have p : 0 < t := lt_trans (by norm_num : (0:ℝ) < 3/2) ht
    apply (mul_le_mul_of_nonneg_right (remain_le ha t) (by positivity : 0 ≤ sinc t ^ 20)).trans
    rw [abs_of_pos p,sinc_of_ne_zero p.ne',div_pow,
      show (-19:ℝ)=-(↑(19:ℕ):ℝ) by norm_num,rpow_neg p.le,rpow_natCast]
    have u : sin t^20 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 20)]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u (by positivity)) p.le).trans_eq
      (by field_simp)
  apply (setIntegral_mono_on (raw_int ha).integrableOn k measurableSet_Ioi e).trans
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  rw [show (-19:ℝ)+1=-(↑(18:ℕ):ℝ) by norm_num,rpow_neg (by norm_num),rpow_natCast]
  norm_num

theorem raw_half {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), raw a t) ≤ primitive a b (3/2) - primitive a b a + (2/3:ℝ)^18/18 := by
  have i := raw_int ha
  have e (x y : ℝ) (hy : x ≤ y) : (∫ t in Ioi x, raw a t) =
      (∫ t in Ioc x y, raw a t) + ∫ t in Ioi y, raw a t := by
    have de : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ h k =>
      (not_lt_of_ge h.2) k
    rw [← setIntegral_union de measurableSet_Ioi i.integrableOn i.integrableOn,Ioc_union_Ioi_eq_Ioi hy]
  have v : (∫ t in Ioc 0 a, raw a t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [raw,remain,abs_of_pos ht.1,max_eq_left (sub_nonpos.mpr ht.2),zero_mul]
  rw [e 0 a ha,v,zero_add,e a _ hu]
  exact add_le_add (tail_inner ha hu hb) (raw_outer ha)

theorem avg_excess {a b C : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) (hc : 0 ≤ C)
    (cost : primitive a b (3/2) - primitive a b a + (2/3:ℝ)^18/18 ≤ C*4/5) :
    (∫ t, f t*remain a t) ≤ 2*C := by
  have z := integral_comp_neg_Iic 0 (raw a)
  simp only [raw,remain,sinc_neg,abs_neg,neg_zero] at z
  have w := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic (raw_int ha)
  simp only [raw,remain,compl_Iic] at w
  rw [z] at w
  have v := (raw_half ha hu hb).trans cost
  have tf (x : ℝ) : f x * remain a x = mass⁻¹ * raw a x := by unfold f raw;ring
  simp_rw [tf]
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ mass_pos]
  dsimp [raw,remain] at v ⊢
  linarith [mul_le_mul_of_nonneg_left mass_better hc]

theorem avg_first : (∫ t : ℝ, f t * |t|) ≤ 2*(206/1000) := by
  have v := avg_excess (a:=0) (b:=1) (C:=206/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])
  simpa only [remain,sub_zero,show ∀ x : ℝ, max 0 |x| = |x| from fun x => max_eq_right (abs_nonneg x)] using v

theorem excess_half : (∫ t, f t * remain (1/2) t) ≤ 2*(31/1000) :=
  avg_excess (b:=3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])

theorem excess_one : (∫ t, f t * remain 1 t) ≤ 2*(91/100000) :=
  avg_excess (b:=9/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])

end Band

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


/-! ### Linearity, positivity and continuity of the frequency filter -/

section FilterMap
variable {A : Type*} [CStarAlgebra A] {H x : A}

def lowL (h : IsSelfAdjoint H) : A →ₗ[ℝ] A where
  toFun := low H
  map_add' x y := by
    rw [← drive_identity h,drive_add h,br_add,smul_add,← drive_identity h,← drive_identity h]
    abel
  map_smul' b x := by
    rw [← drive_identity h,drive_real,br_smul,smul_comm,← drive_identity h]
    simp only [RingHom.id_apply,smul_add]

theorem low_fixed (h : IsSelfAdjoint H) (c : Commute x H) : low H x = x := by
  rw [← drive_identity h,drive_zero_comm h c]
  simp [br]

theorem low_joint {G X : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t))
    (hx : Continuous X) : Continuous (fun t => low (G t) (X t)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have u : Tendsto (fun t => ‖X t - X a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto _)
  have v : Tendsto (fun t => ‖low (G t) (X a) - low (G a) (X a)‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((low_cont hg h (X a)).tendsto _)
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [add_zero] using u.add v :
    Tendsto (fun t => ‖X t-X a‖+‖low (G t) (X a)-low (G a) (X a)‖) (𝓝 a) (𝓝 0))
  intro t
  apply (norm_sub_le_norm_sub_add_norm_sub _ (low (G t) (X a)) _).trans
  apply add_le_add_left
  change ‖lowL (h t) (X t) - lowL (h t) (X a)‖ ≤ _
  rw [← map_sub]
  exact low_norm (h t) _

end FilterMap

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

theorem low_single (hN : 2 < N) (s : ℝ) (x : Register N) (i : ℤ) :
    low (H N s) ((shift N).t i x) = (shift N).t i (low (H N s) x) := by
  symm
  apply low_cov (autoL ((shift N).t i)) (Hself hN s)
  intro t
  change (shift N).t i (evolve (H N s) t x) = _
  rw [evolve_map,H,Shift.t_S]

theorem low_lower (hN : 2 < N) {b : ℝ} {x : Register N} (hx : b • (1:Register N) ≤ x)
    (s : ℝ) : b • (1:Register N) ≤ low (H N s) x := by
  let a := b • (1:Register N)
  have e (t : ℝ) : a ≤ evolve (H N s) t x := by
    have p : adj (star (wave (H N s) t)) a = a := by
      rw [adj_fixed (adj_star_mem (wave_unit (Hself hN s) t)) ((Commute.one_left _).smul_left _)]
    rw [← p]
    exact star_left_conjugate_le_conjugate hx _
  have k := integral_mono (f_int.smul_const a) (low_int (Hself hN s) x)
    (fun t => smul_le_smul_of_nonneg_left (e _) (f_nn t))
  rw [integral_smul_const,f_total,one_smul] at k
  exact k

end JW

end
end Theory.KitaevStrict
