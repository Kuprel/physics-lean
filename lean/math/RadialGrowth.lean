import Mathlib
import math.Irreducible

/-!
# Excluding growing solutions of the radial equation

After removing the regular power and exponential from a Coulomb radial
state the remaining equation has the form
  r f'' + (b+1 - 2κr) f' = d f.
A square integrable state makes f small compared with exp(κr) at
arbitrarily large radii. Cauchy's mean value theorem passes that property
to the derivative. For d > 0 the differential equation forces f to vanish.
No series expansion or polynomial assumption is used in this direction.
-/
namespace Theory.RadialGrowth
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

def Small (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < ε → ∃ r, A < r ∧ |f r| < ε * exp (κ*r)

def Equation (κ d : ℝ) (b : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r * deriv (deriv f) r + (b+1-2*κ*r) * deriv f r = d*f r

variable {κ d : ℝ} {f : ℝ → ℝ} {b : ℕ}

theorem small_deriv (hk : 0 < κ) (hf : Differentiable ℝ f) (hs : Small κ f) :
    Small κ (deriv f) := by
  intro A ε he
  let δ := ε / (4 * κ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hfa⟩ := hs A δ hd
  obtain ⟨z,hz,hfz⟩ := hs (a+1/κ) δ hd
  have haz : a < z := (lt_add_of_pos_right _ (by positivity : 0 < 1/κ)).trans hz
  have h2 : 2 * exp (κ*a) ≤ exp (κ*z) := by
    calc
      _ ≤ exp 1 * exp (κ*a) := by
        gcongr
        linarith [add_one_le_exp 1]
      _ = exp (1+κ*a) := (exp_add _ _).symm
      _ ≤ _ := by
        apply exp_le_exp.mpr
        have h := mul_lt_mul_of_pos_left hz hk
        rw [mul_add,mul_div_cancel₀ _ hk.ne'] at h
        linarith
  let g := fun x : ℝ => exp (κ*x)
  have hg (x) : HasDerivAt g (exp (κ*x)*κ) x := by
    simpa using ((hasDerivAt_id' x).const_mul κ).exp
  obtain ⟨r,hr,hr'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f)
    haz hf.continuous.continuousOn (fun x _ => (hf x).hasDerivAt)
    g _ (show Continuous g by unfold g; fun_prop).continuousOn (fun x _ => hg x)
  refine ⟨r,ha.trans hr.1,?_⟩
  have hpos : 0 < g z - g a := sub_pos.mpr (exp_lt_exp.mpr (by nlinarith))
  have hbound : |f z - f a| < 4*δ * (g z - g a) := by
    refine (abs_sub _ _).trans_lt ?_
    unfold g
    nlinarith [mul_le_mul_of_nonneg_left h2 hd.le, mul_pos hd (exp_pos (κ*a))]
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [← abs_of_pos hpos,← abs_mul,hr',abs_mul,abs_of_pos (mul_pos (exp_pos _) hk)]
  rw [abs_of_pos hpos]
  refine (mul_lt_mul_of_pos_right hbound (mul_pos (exp_pos _) hk)).trans_eq ?_
  unfold δ
  field_simp

theorem smooth_deriv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (show ContDiff ℝ (∞ + 1) f by simpa using hf).deriv'

theorem derivative (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt f (deriv f r) r := (hf.differentiable (by simp) r).hasDerivAt

theorem shifted (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f) :
    Equation κ (d+2*κ) (b+1) (deriv f) := by
  intro r hr
  have h₁ := derivative hf r
  have h₂ := derivative (smooth_deriv hf) r
  have h₃ := derivative (smooth_deriv (smooth_deriv hf)) r
  have he := (((hasDerivAt_id' r).mul h₃).add
    ((((hasDerivAt_id' r).const_mul (2*κ)).const_sub ((b:ℝ)+1)).mul h₂)).congr_of_eventuallyEq
      (show (fun x => d*f x) =ᶠ[𝓝 r] _ from
        (eventually_gt_nhds hr).mono fun x hx => (h x hx).symm)
  have eq := he.unique (h₁.const_mul d)
  push_cast
  linarith

def flux (κ : ℝ) (b : ℕ) (f : ℝ → ℝ) (r : ℝ) :=
  r^(b+1) * exp (-2*κ*r) * f r * deriv f r

theorem flux_deriv (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (flux κ b f)
      (r^b * exp (-2*κ*r) * (r * deriv f r ^ 2 + d * f r ^ 2)) r := by
  have he := (((((hasDerivAt_id' r).pow (b+1)).mul
    ((hasDerivAt_id' r).const_mul (-2*κ)).exp).mul (derivative hf r)).mul
      (derivative (smooth_deriv hf) r))
  apply he.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination (r^b * exp (-2*κ*r) * f r) * h r hr

theorem same_sign (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f)
    (hd : 0 < d) (r : ℝ) (hr : 0 < r) : 0 ≤ f r * deriv f r := by
  have hdf := (smooth_deriv hf).continuous
  have hcf := hf.continuous
  have hm : MonotoneOn (flux κ b f) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · unfold flux
      fun_prop
    · rw [interior_Ici]
      exact fun x hx => (flux_deriv hf h x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      change 0 < x at hx
      rw [(flux_deriv hf h x hx).deriv]
      positivity
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr.le
  rw [flux,flux,zero_pow (by omega : b+1 ≠ 0),zero_mul,zero_mul,zero_mul,
    mul_assoc (_ * exp _) (f r)] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

/-- The squared, rescaled derivative is increasing beyond the turning
radius. No choice of the sign of the radial function is needed. -/
theorem scaled_mono (hk : 0 < κ) (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f)
    (hd : 0 < d) :
    MonotoneOn (fun r => (deriv f r * exp (-(κ*r)))^2) (Ici ((b+1)/κ)) := by
  have hdf := (smooth_deriv hf).differentiable (by simp)
  have hcf := hdf.continuous
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact (show Continuous (fun r => (deriv f r * exp (-(κ*r)))^2) by fun_prop).continuousOn
  · exact (show Differentiable ℝ (fun r => (deriv f r * exp (-(κ*r)))^2) by
      fun_prop).differentiableOn
  rw [interior_Ici]
  intro r hr
  change ((b:ℝ)+1)/κ < r at hr
  have hr' : 0 < r := lt_trans (by positivity) hr
  have h0 : 0 ≤ κ*r - ((b:ℝ)+1) := by
    rw [sub_nonneg,mul_comm]; exact ((div_lt_iff₀ hk).mp hr).le
  have h1 : 0 ≤ deriv f r * (deriv (deriv f) r - κ * deriv f r) := by
    apply nonneg_of_mul_nonneg_right _ hr'
    rw [show r * (deriv f r * (deriv (deriv f) r - κ * deriv f r)) =
        d * (f r * deriv f r) + (κ*r - ((b:ℝ)+1)) * deriv f r ^ 2 by
      linear_combination deriv f r * h r hr']
    exact add_nonneg (mul_nonneg hd.le (same_sign hf h hd r hr')) (mul_nonneg h0 (sq_nonneg _))
  change 0 ≤ deriv ((deriv f * fun x => exp ((-fun y => κ * y) x)) ^ 2) r
  rw [(((hdf r).hasDerivAt.mul (((hasDerivAt_id' r).const_mul κ).neg.exp)).pow 2).deriv]
  refine (mul_nonneg (show 0 ≤ 2 * exp (-(κ*r))^2 by positivity) h1).trans_eq ?_
  simp only [Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat]
  norm_num
  ring

theorem vanishes (hk : 0 < κ) (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f)
    (hd : 0 < d) (hs : Small κ f) : ∀ r : ℝ, 0 < r → f r = 0 := by
  have hd' := small_deriv hk (hf.differentiable (by simp)) hs
  have hz (r : ℝ) (hr : ((b:ℝ)+1)/κ < r) : deriv f r = 0 := by
    by_contra hn
    obtain ⟨s,hss,hsmall⟩ := hd' r (|deriv f r| * exp (-(κ*r)))
      (mul_pos (abs_pos.mpr hn) (exp_pos _))
    have hm := scaled_mono hk hf h hd (mem_Ici.mpr hr.le)
      (mem_Ici.mpr (hr.trans hss).le) hss.le
    rw [sq_le_sq,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),
      exp_neg,← div_eq_mul_inv] at hm
    rw [exp_neg (κ*s),← div_eq_mul_inv] at hm
    rw [exp_neg,← div_eq_mul_inv,← div_lt_iff₀ (exp_pos _)] at hsmall
    exact hsmall.not_ge hm
  have hsq : MonotoneOn (fun r => f r ^ 2) (Ici 0) := by
    have hdf := hf.differentiable (by simp)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (hdf.continuous.pow 2).continuousOn
      (hdf.pow 2).differentiableOn
    rw [interior_Ici]
    intro r hr
    rw [((derivative hf r).pow 2).deriv]
    simpa [mul_assoc] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (same_sign hf h hd r hr)
  intro r hr
  let s := max r (((b:ℝ)+1)/κ) + 1
  have hrs : r < s := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hs' : ((b:ℝ)+1)/κ < s := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have he : deriv f =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_gt_nhds hs').mono fun x hx => hz _ hx
  have he' := h s (hr.trans hrs)
  rw [hz _ hs',he.deriv_eq,deriv_const',mul_zero,mul_zero,add_zero] at he'
  have h0 := (mul_eq_zero.mp he'.symm).resolve_left hd.ne'
  have hle := hsq (mem_Ici.mpr hr.le) (mem_Ici.mpr (hr.trans hrs).le) hrs.le
  dsimp only at hle
  rw [h0] at hle
  nlinarith

theorem origin (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f) :
    (b+1:ℝ) * deriv f 0 = d * f 0 := by
  have h₁ := hf.continuous
  have h₂ := (smooth_deriv hf).continuous
  have h₃ := (smooth_deriv (smooth_deriv hf)).continuous
  have he : EqOn (fun r => r * deriv (deriv f) r + (b+1-2*κ*r) * deriv f r)
      (fun r => d*f r) (Ioi 0) := fun r hr => h r hr
  have hc := he.closure (by fun_prop) (by fun_prop)
  rw [closure_Ioi] at hc
  simpa using hc (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)

/-- If the radial factor survives, the shifted coefficient must hit
zero at a finite integer step. -/
theorem terminate (hk : 0 < κ) (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f)
    (hs : Small κ f) (hn : ∃ r : ℝ, 0 < r ∧ f r ≠ 0) :
    ∃ j : ℕ, d + 2*κ*j = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-d / (2*κ))
  have ht : 0 < d + 2*κ*N := by
    have ht' := (div_lt_iff₀ (by positivity : 0 < 2*κ)).mp hN
    linarith
  clear hN
  induction N generalizing f d b with
  | zero =>
    obtain ⟨r,hr,hnr⟩ := hn
    exact (hnr (vanishes hk hf h (by simpa using ht) hs r hr)).elim
  | succ n ih =>
    by_cases hd : d = 0
    · exact ⟨0,by simp [hd]⟩
    have hn' : ∃ r : ℝ, 0 < r ∧ deriv f r ≠ 0 := by
      by_contra! hz
      obtain ⟨r,hr,hnr⟩ := hn
      have he : deriv f =ᶠ[𝓝 r] fun _ => 0 :=
        (eventually_gt_nhds hr).mono fun x hx => hz x hx
      have he' := h r hr
      rw [hz _ hr,he.deriv_eq,deriv_const',mul_zero,mul_zero,add_zero] at he'
      exact (mul_ne_zero hd hnr) he'.symm
    obtain ⟨j,hj⟩ := ih (smooth_deriv hf) (shifted hf h)
      (small_deriv hk (hf.differentiable (by simp)) hs) hn' (by push_cast at ht; linarith)
    exact ⟨j+1,by push_cast; linarith⟩

/-- A normalizable solution is determined by its regular value at zero. -/
theorem zero_of_origin (hk : 0 < κ) (hf : ContDiff ℝ ∞ f) (h : Equation κ d b f)
    (hs : Small κ f) (h0 : f 0 = 0) : ∀ r : ℝ, 0 < r → f r = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-d / (2*κ))
  have ht : 0 < d + 2*κ*N := by
    have ht' := (div_lt_iff₀ (by positivity : 0 < 2*κ)).mp hN
    linarith
  clear hN
  induction N generalizing f d b with
  | zero => exact vanishes hk hf h (by simpa using ht) hs
  | succ n ih =>
    have hd := origin hf h
    rw [h0,mul_zero] at hd
    have h' := ih (smooth_deriv hf) (shifted hf h)
      (small_deriv hk (hf.differentiable (by simp)) hs)
      ((mul_eq_zero.mp hd).resolve_left (by positivity)) (by push_cast at ht; linarith)
    intro r hr
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hr hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn
    rw [h' _ ht.1,h0,sub_zero,sub_zero] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right hr.ne'

end
end Theory.RadialGrowth
