import math.QEDParameter

/-!
# Feynman triangle and Euclidean integral for three propagators

The parameters are x = ut, y = u(1−t), z = 1−u. The Jacobian u is
included in the integral. Work first in the region of positive denominators.
-/
namespace Theory.FormFactor.Loop
noncomputable section
open QEDScattering (Four)
open QEDLoop (mix)
open Real MeasureTheory Filter Set Topology Module

theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < mix a b t := by
  rcases ht.1.eq_or_lt with h|h
  · simpa [mix,← h]
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

theorem combine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in (0:ℝ)..1, 2*u/(mix a b u)^3) = 1/a^2/b := by
  have hn (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : mix a b u ≠ 0 :=
    (mix_pos ha hb (by rwa [uIcc_of_le zero_le_one] at hu)).ne'
  have hd : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun x => (x/mix a b x)^2/b) (2*u/(mix a b u)^3) u := by
    intro u hu
    have h := hn u hu
    have hg : HasDerivAt (mix a b) (a-b) u := by
      unfold mix
      simpa [sub_eq_add_neg] using! (((hasDerivAt_id' u).mul_const a).add
        (((hasDerivAt_id' u).const_sub 1).mul_const b))
    convert (((hasDerivAt_id' u).div hg h).pow 2).div_const b using 1
    all_goals try rfl
    simp only [Pi.div_apply,Nat.reduceSub,pow_one]
    field_simp
    unfold mix
    ring
  have hc : ContinuousOn (fun u => 2*u/(mix a b u)^3) (uIcc (0:ℝ) 1) :=
    ContinuousOn.div₀ (by fun_prop) (by unfold mix; fun_prop) (fun u hu => pow_ne_zero _ (hn u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [mix]

theorem triangle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, 2*u/(mix (mix a b t) c u)^3) = 1/(a*b*c) := by
  rw [← div_div,← QEDLoop.feynman ha hb,← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun t ht =>
    combine (mix_pos ha hb (by rwa [uIcc_of_le zero_le_one] at ht)) hc

def delta (m s l u t : ℝ) := (m^2+s*t*(1-t))*u^2 + l^2*(1-u)

/-- Reflection of the integration interval interchanges the two
fermion weights, preserving the propagator factor. -/
theorem exchange (m s l u : ℝ) (f : ℝ → ℝ → ℝ → ℂ) :
    (∫ t in (0:ℝ)..1, f (u*t) (u*(1-t)) (delta m s l u t)) =
      ∫ t in (0:ℝ)..1, f (u*(1-t)) (u*t) (delta m s l u t) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => f (u*t) (u*(1-t)) (delta m s l u t)) (a := (0:ℝ)) (b := 1) 1
  have hd (t : ℝ) : delta m s l u (1-t) = delta m s l u t := by unfold delta; ring
  simpa only [sub_self,sub_zero,sub_sub_cancel,hd] using h.symm

def loopMomentum (k p r : Four) (u t : ℝ) := (u*t) • k + (u*(1-t)) • p + r

def inverse (m : ℝ) (p : Four) := m^2 + Soft.dot p p

theorem complete_square {m : ℝ} {p k : Four} (hp : Soft.dot p p = -m^2)
    (hk : Soft.dot k k = -m^2) (l u t : ℝ) (r : Four) :
    let w := loopMomentum k p r u t
    mix (mix (inverse m (k-w)) (inverse m (p-w)) t) (inverse l w) u =
      Soft.dot r r + delta m (Soft.dot (k-p) (k-p)) l u t := by
  have h (a b : Four) : Soft.dot (a-b) (a-b) =
      Soft.dot a a + Soft.dot b b - 2*Soft.dot a b := by
    simp only [QED.dot_expand,Pi.sub_apply]
    ring
  dsimp only
  unfold inverse
  simp only [h,hp,hk]
  unfold loopMomentum mix delta
  simp only [QED.dot_expand,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination -(u*t)^2 * hk - (u*(1-t))^2 * hp

abbrev WickSpace := EuclideanSpace ℝ (Fin 4)

theorem unit_volume :
    (volume : Measure WickSpace).real (Metric.ball 0 1) = π^2/2 := by
  rw [Measure.real,EuclideanSpace.volume_ball]
  norm_num [show (4:ℝ)/2+1 = 2+1 by norm_num, Gamma_add_one, Gamma_one]
  rw [show √π ^ 4 = π^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt pi_pos.le]]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem radial3 {D : ℝ} (hD : 0 < D) :
    (∫ r in Ioi (0:ℝ), r^3 * (1/(r^2+D)^3)) = 1/(4*D) := by
  let F (r : ℝ) := (r^2/(r^2+D))^2/(4*D)
  have d : ∀ r ∈ Ici (0:ℝ), HasDerivAt F (r^3*(1/(r^2+D)^3)) r := by
    intro r _
    have g := (hasDerivAt_id' r).pow 2
    convert ((g.div (g.add_const D) (show r^2+D ≠ 0 by positivity)).pow 2).div_const (4*D) using 1
    all_goals try rfl
    simp only [Pi.div_apply,Pi.pow_apply,Nat.reduceSub,pow_one]
    field_simp
    ring
  have n : ∀ r ∈ Ioi (0:ℝ), 0 ≤ r^3*(1/(r^2+D)^3) := by
    intro r hr
    have : 0 < r := hr
    positivity
  have lt : Tendsto (fun r : ℝ => r^2+D) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hD.le)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have l : Tendsto F atTop (𝓝 (1/(4*D))) := by
    have t := (((lt.const_div_atTop D).const_sub 1).pow 2).div_const (4*D)
    rw [sub_zero,one_pow] at t
    exact t.congr fun r => by dsimp [F]; field_simp; ring
  simpa [F] using integral_Ioi_of_hasDerivAt_of_nonneg' d n l

theorem wick {D : ℝ} (hD : 0 < D) :
    (∫ r : WickSpace, 1/(‖r‖^2+D)^3) = π^2/(2*D) := by
  rw [integral_fun_norm_addHaar (volume : Measure WickSpace) (fun s => 1/(s^2+D)^3),
    unit_volume]
  simp only [WickSpace,finrank_euclideanSpace_fin,Nat.reduceSub,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,radial3 hD]
  ring

end
end Theory.FormFactor.Loop
