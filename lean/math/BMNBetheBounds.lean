import math.BMNBetheAngle
import math.BMNBethePair
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite bounds for the scattering phase and the mode displacement
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set

variable {x w a : ℝ}

theorem log_cos_strict (ha : 0 ≤ a) (hx : x < π/2) (p : a < x) :
    -tan x * (x-a) < log (cos x / cos a) ∧ log (cos x / cos a) < -tan a * (x-a) := by
  have l := p.le
  have c {u : ℝ} (h : u ∈ Icc a x) : 0 < cos u :=
    cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2.trans_lt hx⟩
  rw [log_div (c ⟨l,le_rfl⟩).ne' (c ⟨le_rfl,l⟩).ne']
  have k (u : ℝ) (h : u ∈ Icc a x) :
      HasDerivAt (fun t => log (cos t)) (-tan u) u := by
    rw [tan_eq_sin_div_cos,← neg_div]
    exact (hasDerivAt_cos u).log (c h).ne'
  obtain ⟨u,b,d⟩ := exists_hasDerivAt_eq_slope (fun t => log (cos t))
    (fun t => -tan t) p (fun t ht => (k t ht).continuousAt.continuousWithinAt)
    (fun t ht => k t (Ioo_subset_Icc_self ht))
  rw [← (eq_div_iff (sub_pos.mpr p).ne').mp d]
  have m := tan_lt_tan_of_nonneg_of_lt_pi_div_two ha (b.2.trans hx) b.1
  have n := tan_lt_tan_of_nonneg_of_lt_pi_div_two (ha.trans b.1.le) hx b.2
  exact ⟨mul_lt_mul_of_pos_right (neg_lt_neg n) (sub_pos.mpr p),
    mul_lt_mul_of_pos_right (neg_lt_neg m) (sub_pos.mpr p)⟩

theorem log_cos_between (ha : 0 ≤ a) (hx : x < π/2) (l : a ≤ x) :
    -tan x * (x-a) ≤ log (cos x / cos a) ∧ log (cos x / cos a) ≤ -tan a * (x-a) := by
  rcases l.eq_or_lt with rfl | p
  · have c := cos_pos_of_mem_Ioo (show a ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],hx⟩)
    simp [div_self c.ne']
  obtain ⟨m,n⟩ := log_cos_strict ha hx p
  exact ⟨m.le,n.le⟩

theorem alpha_interval (hx : x ∈ Ioo 0 (π/2)) (hw : 1 ≤ w) :
    0 < alpha x w ∧ alpha x w ≤ x := by
  have hp := zero_lt_one.trans_le hw
  have h : -(π/2) < x := by linarith [hx.1,pi_pos]
  have p : 0 < tan x := by
    rw [tan_eq_sin_div_cos]
    exact div_pos (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos]))
      (cos_pos_of_mem_Ioo ⟨h,hx.2⟩)
  exact ⟨arctan_pos.mpr (div_pos p hp),le_trans
    (arctan_le_arctan_iff.mpr (div_le_self p.le hw)) (arctan_tan h hx.2).le⟩

theorem dressing_bound (hx : x ∈ Ioo 0 (π/2)) (hw : 1 ≤ w) :
    -2*(w-1)*(x-alpha x w) ≤ dressing x w ∧ dressing x w ≤ 0 := by
  obtain ⟨a,b⟩ := alpha_interval hx hw
  obtain ⟨l,u⟩ := log_cos_between a.le hx.2 b
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
  have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hx.1,pi_pos],hx.2⟩)
  have hp := zero_lt_one.trans_le hw
  have hr : 0 < rapidity x w := div_pos (by positivity) hs
  have k : rapidity x w * tan x = w := by
    rw [rapidity,tan_eq_sin_div_cos]
    field_simp
  have t : rapidity x w * tan (alpha x w) = 1 := by
    rw [alpha,tan_arctan,← mul_div_assoc,k,div_self hp.ne']
  rw [closed_form hx hp,axis]
  constructor
  · linear_combination 2*rapidity x w*l + 2*(x-alpha x w)*k
  linear_combination 2*rapidity x w*u - 2*(x-alpha x w)*t

variable {J n : ℕ} {d g : ℝ}

theorem Solution.bounds (h : Solution J n g d x) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    ((J:ℝ)+1)*x ≤ phaseSize n ∧ phaseSize n ≤ (J+2*freq J g x)*x := by
  have hx : x ∈ Ioo 0 (π/2) := ⟨h.pos,h.small⟩
  obtain ⟨l,u⟩ := dressing_bound hx (freq_ge J hg x)
  obtain ⟨p,q⟩ := alpha_interval hx (freq_ge J hg x)
  have f : 0 ≤ (2*freq J g x-1)*alpha x (freq J g x) :=
    mul_nonneg (by linarith [freq_ge J hg x]) p.le
  have r := h.branch
  change ((J:ℝ)+2)*x = phaseSize n + alpha x (freq J g x) + d*dressing x (freq J g x) at r
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos hd.1 u]
  linarith [mul_le_mul_of_nonpos_right hd.2 u]


theorem Solution.freq_le (h : Solution J n g d x) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    freq J g x ≤ frequency g n := by
  have p : 0 ≤ waveNumber J x := by
    have hs := h.sin_pos
    unfold waveNumber
    positivity
  have u : waveNumber J x ≤ n := by
    rw [waveNumber,div_mul_eq_mul_div,div_le_iff₀ pi_pos]
    have a := (h.bounds hg hd).1
    unfold phaseSize at a
    linarith [h.pos,mul_le_mul_of_nonneg_left (sin_le h.pos.le) (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  rw [freq,frequency,band]
  gcongr

theorem Solution.interval (h : Solution J n g d x) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    x ∈ Icc (phaseSize n/(J+2*frequency g n)) (angle J n) := by
  obtain ⟨l,u⟩ := h.bounds hg hd
  have hp := frequency_pos hg n
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact u.trans (mul_le_mul_of_nonneg_right (by linarith [h.freq_le hg hd]) h.pos.le)
  rw [angle,le_div_iff₀ (by positivity),mul_comm]
  exact l

theorem Solution.error (h : Solution J n g d x) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    x ≤ phaseSize n-J*x ∧ phaseSize n-J*x ≤ 2*frequency g n*angle J n := by
  obtain ⟨l,u⟩ := h.bounds hg hd
  refine ⟨by linarith,le_trans (b := 2*freq J g x*x) (by linarith) ?_⟩
  have hx := h.pos
  exact mul_le_mul (by linarith [h.freq_le hg hd]) (h.interval hg hd).2 hx.le
    (mul_nonneg (by norm_num) (frequency_pos hg n).le)

end
end Theory.PlaneWave.Bethe
