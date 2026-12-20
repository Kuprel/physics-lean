import math.EventForty

/-!
# Outward degree bounds from exact inequalities for the squared sine

The upper estimate uses two applications of monotonicity starting
from the cubic lower estimate for sine. The lower estimate evaluates
that cubic at half the argument and uses the double-angle identity.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real

private theorem cos_four {x : ℝ} (h : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24 := by
  let f (t : ℝ) := 1-t^2/2+t^4/24-cos t
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop)
    intro t ht
    have a : 0 ≤ t := interior_subset ht
    have e : deriv f t = sin t - (t-t^3/6) := by
      simp (disch := fun_prop) [f]
      ring
    rw [e]
    exact sub_nonneg.mpr (sin_ge_sub_cube a)
  have v : f 0 ≤ f x := m (by simp) h h
  simpa [f,sub_nonneg] using v

theorem sin_five {x : ℝ} (h : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120 := by
  let f (t : ℝ) := t-t^3/6+t^5/120-sin t
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop)
    intro t ht
    have a : 0 ≤ t := interior_subset ht
    have e : deriv f t = (1-t^2/2+t^4/24)-cos t := by
      simp (disch := fun_prop) [f]
      ring
    rw [e]
    exact sub_nonneg.mpr (cos_four a)
  have v : f 0 ≤ f x := m (by simp) h h
  simpa [f,sub_nonneg] using v

private theorem too_small {α x : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (r : α ≤ x) (k : x ≤ π/2) :
    sin α^2 ≤ (x-x^3/6+x^5/120)^2 := by
  have e := sin_le_sin_of_le_of_le_pi_div_two (by linarith [p.1]) k r
  exact pow_le_pow_left₀ (sin_pos_of_pos_of_lt_pi p.1 (by linarith [p.2,pi_pos])).le
    (e.trans (sin_five (p.1.le.trans r))) _

private theorem too_large {α t : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (r : 2*t ≤ α) (h : 0 < t) (k : t < 1/2) :
    4*(t-t^3/6)^2*(1-(t-t^3/6)^2) ≤ sin α^2 := by
  have a := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) p.2.le r
  have b : sin (2*t)^2 ≤ sin α^2 := pow_le_pow_left₀
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [p.2,pi_pos])).le a _
  have g : 0 ≤ t-t^3/6 := by
    have w := pow_le_pow_left₀ h.le (show t ≤ 1 by linarith) 2
    nlinarith only [h,mul_le_mul_of_nonneg_right w h.le]
  have u := pow_le_pow_left₀ g (sin_ge_sub_cube h.le) 2
  have v := (sin_sq_le_sq (x:=t)).trans (pow_le_pow_left₀ h.le k.le 2)
  apply le_trans _ b
  rw [sin_two_mul,mul_pow,cos_sq']
  have w : 0 ≤ 1 - sin t^2 - (t-t^3/6)^2 := by linarith only [v,u]
  linarith only [mul_nonneg (sub_nonneg.mpr u) w]

def degrees (α : ℝ) := 180*α/π

def lowTest (d : ℝ) :=
  let x := d*3.1416/180
  (x-x^3/6+x^5/120)^2

def highTest (d : ℝ) :=
  let t := d*3.1415/360
  4*(t-t^3/6)^2*(1-(t-t^3/6)^2)

theorem degree_interval {α a b l h : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (s : a ≤ sin α^2 ∧ sin α^2 ≤ b)
    (c : 0 ≤ l ∧ l ≤ 80 ∧ 0 < h ∧ h ≤ 50)
    (u : lowTest l < a) (v : b < highTest h) :
    l < degrees α ∧ degrees α < h := by
  obtain ⟨m,n,w,y⟩ := c
  rw [degrees,lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
  constructor
  · by_contra! k
    have z : α ≤ l*3.1416/180 := by linarith only [k,mul_le_mul_of_nonneg_left pi_lt_d4.le m]
    exact (not_lt.mpr (s.1.trans (too_small p z (by linarith only [n,pi_gt_d4])))) u
  · by_contra! k
    have z : 2*(h*3.1415/360) ≤ α := by
      linarith only [k,mul_le_mul_of_nonneg_left pi_gt_d4.le w.le]
    exact (not_lt.mpr ((too_large p z (by positivity) (by linarith only [y])).trans s.2)) v

theorem ideal_degrees {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (s : 194960367/1396912451 < sin α^2 ∧ sin α^2 < 1434702249/9814663397) :
    21.93 < degrees α ∧ degrees α < 22.48 :=
  degree_interval p ⟨s.1.le,s.2.le⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

theorem Forty.degrees_bound {α : ℝ} (p : α ∈ Ioo (0:ℝ) (π/2))
    (s : (forecastBand Forty.first Forty.second Forty.source).Holds (sin α^2)) :
    21.50 < degrees α ∧ degrees α < 22.94 :=
  degree_interval p ⟨(Forty.limits s).1.le,(Forty.limits s).2.le⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])

end
end Theory.EventGeometry.Spherical
