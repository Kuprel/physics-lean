import math.HyperbolicStencil

/-!
# Slice energy, translation and integration by parts

Correlations are integrated over all of space. Compact support is needed
on only one factor to justify linearity and differentiation.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {K : Set Space} {f g z : Scalar} {t C : ℝ}

def pair (t : ℝ) (f g : Scalar) := ∫ x : Space, f (t,x) * g (t,x)

def mass (t : ℝ) (f : Scalar) := pair t f f

theorem mass_nonneg (t f) : 0 ≤ mass t f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem Localized.integrable (hf : Localized K f) (hk : IsCompact K) (t : ℝ) :
    Integrable (fun x : Space => f (t,x)) :=
  (hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hk fun x hx => hf.outside (t,x) hx)

theorem pair_flip (t f g) : pair t f g = pair t g f := by
  simp only [pair,mul_comm]

theorem pair_mul (t f g z) : pair t f (g*z) = pair t (f*g) z := by
  simp only [pair,Pi.mul_apply,mul_assoc]

theorem pair_add (hk : IsCompact K) (hf : Localized K f) (hg : ContDiff ℝ ∞ g)
    (hz : ContDiff ℝ ∞ z) : pair t f (g+z) = pair t f g + pair t f z := by
  simp only [pair,Pi.add_apply,mul_add]
  exact integral_add ((hf.mul hg).integrable hk t) ((hf.mul hz).integrable hk t)

theorem pair_sub (hk : IsCompact K) (hf : Localized K f) (hg : ContDiff ℝ ∞ g)
    (hz : ContDiff ℝ ∞ z) : pair t f (g-z) = pair t f g - pair t f z := by
  simp only [pair,Pi.sub_apply,mul_sub]
  exact integral_sub ((hf.mul hg).integrable hk t) ((hf.mul hz).integrable hk t)

theorem pair_sum {I : Type} (s : Finset I) (hk : IsCompact K) (hf : Localized K f)
    {G : I → Scalar} (hg : ∀ i, ContDiff ℝ ∞ (G i)) :
    pair t f (∑ i ∈ s, G i) = ∑ i ∈ s, pair t f (G i) := by
  simp only [pair,Finset.sum_apply,Finset.mul_sum]
  exact integral_finsetSum s fun i _ => (hf.mul (hg i)).integrable hk t

theorem Localized.slice_rate (hf : Localized K f) (hk : IsCompact K) (t) :
    HasDerivAt (fun s => ∫ x : Space, f (s,x)) (∫ x : Space, dir T f (t,x)) t := by
  have d := (under_integral (μ := volume) (H := f) isOpen_univ hk
    (fun _ _ _ _ => hf.smooth.contDiffAt) (mem_univ t)).hasDerivAt
  have hi : IntegrableOn (fun y => dx f (t,y)) K volume :=
    slice_int (H := dx f) hk (fun _ _ => dx_smooth hf.smooth.contDiffAt)
  rw [ContinuousLinearMap.integral_apply hi] at d
  change HasDerivAt (fun s => ∫ y in K, f (s,y)) (∫ y in K, dir T f (t,y)) t at d
  have e (s) : (∫ x in K, f (s,x)) = ∫ x, f (s,x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf.outside (s,x) hx)
  simp_rw [e,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => (hf.diff hk T).outside (t,x) hx)] at d
  exact d

theorem mass_rate (hk : IsCompact K) (hf : Localized K f) (t : ℝ) :
    HasDerivAt (fun s => mass s f) (2 * pair t f (dir T f)) t := by
  let F := f*f
  have hs : Localized K F := hf.mul hf.smooth
  have d := hs.slice_rate hk t
  change HasDerivAt (fun s => mass s f) (∫ x : Space, dir T F (t,x)) t at d
  convert d using 1
  rw [pair,← integral_const_mul]
  congr 1
  funext x
  unfold F
  rw [dir_product hf.smooth hf.smooth]
  ring

theorem smooth_translate (hf : ContDiff ℝ ∞ f) (v) : ContDiff ℝ ∞ (translate v f) :=
  hf.comp (contDiff_id.add contDiff_const)

def move (s : ℝ) (k : Index) (f : Scalar) := translate (s • axis k) f

theorem move_at (s k f t x) :
    move s k f (t,x) = f (t,x + s • Pi.single k (1:ℝ)) := by
  simp [move,translate,axis]

theorem move_mass (s k f t) : mass t (move s k f) = mass t f := by
  simp only [mass,pair,move_at]
  exact integral_add_right_eq_self (fun x => f (t,x) * f (t,x)) _

theorem move_pair (s k f g t) : pair t f (move s k g) = pair t (move (-s) k f) g := by
  unfold pair
  conv_rhs => rw [← integral_add_right_eq_self _ (s • Pi.single k (1:ℝ))]
  simp [move_at,neg_smul]

theorem pair_delta (hk : IsCompact K) (hf : Localized K f) (hg : ContDiff ℝ ∞ g)
    (h k) : pair t f (delta h k g) =
      (pair t f (move h k g) - pair t f (move (-h) k g)) / (2*h) := by
  unfold move
  rw [← pair_sub hk hf (smooth_translate hg _) (smooth_translate hg _)]
  simp only [pair,Pi.sub_apply,delta,translate,← mul_div_assoc,integral_div]

theorem skew_delta (hk : IsCompact K) (hf : Localized K f) (hg : Localized K g)
    (h k) : pair t f (delta h k g) = -pair t g (delta h k f) := by
  rw [pair_delta hk hf hg.smooth,pair_delta hk hg hf.smooth,move_pair,move_pair (-h),
    neg_neg,pair_flip t (move _ _ _) _,pair_flip t (move _ _ _) _]
  ring

theorem move_derivative (hg : ContDiff ℝ ∞ g) (p k s) :
    HasDerivAt (fun a => move a k g p) (move s k (dir (axis k) g) p) s := by
  have h : HasDerivAt (fun a : ℝ => p + a • axis k) (axis k) s := by
    simpa using (((hasDerivAt_id' s).smul_const (axis k)).const_add p)
  exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h

theorem correlation (hk : IsCompact K) (hf : Localized K f)
    (hg : ContDiff ℝ ∞ g) (t k s) :
    HasDerivAt (fun a => pair t f (move a k g)) (pair t f (move s k (dir (axis k) g))) s := by
  let F : Scalar := fun p => f (t,p.2) * move p.1 k g (t,p.2)
  have hs : Localized K F :=
    ⟨(hf.smooth.comp (contDiff_const.prodMk contDiff_snd)).mul (hg.comp
      ((contDiff_const.prodMk contDiff_snd).add (contDiff_fst.smul contDiff_const))),
      fun p hp => by simp only [F,hf.outside (t,p.2) hp,zero_mul]⟩
  have e (x) : dir T F (s,x) = f (t,x) * move s k (dir (axis k) g) (t,x) :=
    (time_derivative hs.smooth x s).unique ((move_derivative hg (t,x) k s).const_mul (f (t,x)))
  have d := hs.slice_rate hk s
  simp_rw [e] at d
  exact d

theorem mean_bound {F G : ℝ → ℝ} (hd : ∀ s, HasDerivAt F (G s) s)
    (hb : ∀ s, |G s| ≤ C) (x y) : |F x - F y| ≤ C * |x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)
    ).norm_image_sub_le_of_norm_deriv_le (f := F)
      (fun s _ => (hd s).differentiableAt)
      (fun s _ => by rw [(hd s).deriv,Real.norm_eq_abs]; exact hb s)
      (mem_univ y) (mem_univ x)

theorem Localized.square (hf : Localized K f) (hk : IsCompact K) (t : ℝ) :
    Integrable (fun x : Space => f (t,x) * f (t,x)) :=
  (hf.mul hf.smooth).integrable hk t

theorem weighted (hk : IsCompact K) (hf : Localized K f) (hg : Localized K g)
    (hc : 0 ≤ C) (hz : ∀ x, |z (t,x)| ≤ C) (s k) :
    |pair t f (z * move s k g)| ≤ C * (mass t f + mass t g) := by
  have ig : Integrable (fun x => move s k g (t,x) * move s k g (t,x)) := by
    simp only [move_at]
    exact (measurePreserving_add_right volume _).integrable_comp_of_integrable (hg.square hk t)
  rw [← move_mass s k g t]
  unfold mass pair
  rw [← integral_add (hf.square hk t) ig,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (((hf.square hk t).add ig).const_mul C)
      (Eventually.of_forall fun x => ?_))
  simp only [Pi.mul_apply,abs_mul]
  rw [mul_left_comm]
  refine mul_le_mul (hz x) ?_ (by positivity) hc
  nlinarith [sq_nonneg (|f (t,x)| - |move s k g (t,x)|),sq_abs (f (t,x)),
    sq_abs (move s k g (t,x)),sq_nonneg (f (t,x)),sq_nonneg (move s k g (t,x))]


@[simp] theorem move_zero (k) (f : Scalar) : move 0 k f = f := by
  funext p
  simp [move,translate]

theorem young_pair (hk : IsCompact K) (hf : Localized K f) (hg : Localized K g)
    (t : ℝ) : |pair t f g| ≤ mass t f + mass t g := by
  simpa using
    weighted (t:=t) (z := 1) hk hf hg zero_le_one (fun _ => by simp) 0 0

theorem mass_bound (hk : IsCompact K) (hf : Localized K f)
    (hc : ∀ x, |f (t,x)| ≤ C) :
    mass t f ≤ volume.real K * C^2 := by
  have e : mass t f = ∫ x in K, f (t,x) * f (t,x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hf.outside (t,x) hx,zero_mul])).symm
  rw [e]
  calc
    _ ≤ ∫ _ in K, C^2 := by
      refine integral_mono ((hf.square hk t).integrableOn)
        (integrableOn_const hk.measure_lt_top.ne) ?_
      intro x
      exact (sq_le_sq.mpr ((hc x).trans (le_abs_self C))) |>.trans'
        (le_of_eq (sq (f (t,x))).symm)
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

end
end Theory.Hyperbolic
