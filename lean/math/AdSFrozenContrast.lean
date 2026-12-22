import math.AdSSpeedRatio

/-!
# Detecting near trapping from radial speed contrast

All measurements in this file are taken at one fixed time. Only a
bounded ratio of radii is allowed. This removes the overall clock
normalization from the test.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t x y L R ε : ℝ}
  (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
  (p : x ∈ interiorRadius) (q : y ∈ interiorRadius)
include h u p

theorem outsize (v : 0 < R) (a : s.A (t,x) < 3/(4*R)) (e : 2*x ∈ interiorRadius) :
    R * s.speed (t,x) < s.speed (t,2*x) := by
  apply lt_of_mul_lt_mul_left _ (pos h u (Ioo_subset_Icc_self p)).le
  rw [← mul_assoc]
  refine lt_of_lt_of_le ?_ (double_speed h u p e)
  apply mul_lt_mul_of_pos_right _ (one_pos.trans_le (speed_ge h u p))
  linarith only [(lt_div_iff₀ (by positivity : 0 < 4*R)).mp a]

include q in
theorem speed_witness (l : x < y) (c : y ≤ 1) (b : y ≤ L*x) (v : 0 < ε)
    (a : exp (log (16*L^2)/ε) * s.speed (t,x) < s.speed (t,y)) :
    ∃ z ∈ Ioo x y, s.A (t,z) < ε := by
  obtain ⟨z,m,r⟩ := slope_readout h u p q l
  have w := between p q (Ioo_subset_Icc_self m)
  have d := pos h u (Ioo_subset_Icc_self w)
  refine ⟨z,m,?_⟩
  by_contra! j
  have k := one_pos.trans_le (speed_ge h u p)
  have o := one_pos.trans_le (speed_ge h u q)
  have g := (div_lt_iff₀ v).mp
    ((lt_log_iff_exp_lt (div_pos o k)).mpr ((lt_div_iff₀ k).mpr a))
  have t₀ := log_nonneg ((one_le_div k).mpr
    (speed_mono h u (Ioo_subset_Ico_self p) (Ioo_subset_Ico_self q) l.le))
  have e : factor y / factor x ≤ 16*L^2 := by
    rw [div_le_iff₀ (coeff p).1]
    have e₁ := pow_le_pow_left₀ q.1.le b 2
    have e₂ := mul_le_mul_of_nonneg_left (factor_ge p) (sq_nonneg L)
    linarith only [e₁,e₂,factor_upper q c]
  have f := log_le_log (div_pos (coeff q).1 (coeff p).1) e
  have hL : 1 ≤ L := le_of_mul_le_mul_right (by rw [one_mul]; exact l.le.trans b) p.1
  have n := mul_nonneg d.le (log_nonneg (show 1 ≤ 16*L^2 by nlinarith only [hL]))
  linarith only [g,r,mul_le_mul_of_nonneg_left j t₀,
    mul_le_mul_of_nonneg_left f (sub_nonneg.mpr (A_le h u w)),n]

end
end Theory.AdSConcentration
