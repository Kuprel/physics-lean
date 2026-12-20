import math.EventFlashFinite

/-!
# Proper-time bounds including finite windings

The numerical bounds use only information available before a flash
is timed. The unknown point of emission enters through a single
upper bound on the width in reciprocal radius.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

variable {G : Exterior} {n : ℕ} {d : ℝ}

theorem Receiver.floor (R : Receiver G) {K k t ω L c : ℝ}
    (v : 1 ≤ K) (r : -R.Ω ≤ (K-1)*√(G.A G.p))
    (u : G.A G.p ≤ 0.03744) (z : R.width ≤ 0.392)
    (a : 0.81639 ≤ c) (w : ω ≤ R.Ω)
    (h : 0 ≤ d) (m : k ≤ n) (b : 0 < k) (l : 0 < L) (p : 0 < t)
    (f : 0.03744+(K*0.392/(6.283*k))^2 ≤ t^2)
    (e : (t-ω)*L ≤ 6.283*0.81639) :
    L < c*R.gap d n := by
  have y : 6.283*k ≤ lap d n := by
    rw [lap]
    linarith only [h,m,mul_le_mul_of_nonneg_right pi_gt_d4.le b.le,
      mul_le_mul_of_nonneg_left m pi_pos.le]
  have j : 0 < 6.283*k := by positivity
  have i := j.trans_le y
  have o : 0 < K := one_pos.trans_le v
  have q : K*R.width/lap d n ≤ K*0.392/(6.283*k) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left z o.le) j y
  have s := (R.finite_interval v r i).2
  have g := pow_le_pow_left₀ (div_pos (mul_pos o R.width_pos) i).le q 2
  have x : R.Ω+2*π/R.interval (lap d n) < t := by
    nlinarith only [s,u,g,f,p]
  have hb := R.interval_pos i.le
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hb] at x
  rw [R.gap_eq]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*π by positivity)
  linarith only [mul_lt_mul_of_pos_right x l,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w hb.le) l.le,
    mul_le_mul_of_nonneg_right e hb.le,
    mul_le_mul_of_nonneg_right (mul_le_mul pi_gt_d4.le a (by norm_num) pi_pos.le) hb.le]

namespace Flash
variable (F : Flash G)

structure Window : Prop where
  peak : G.A G.p ≤ 0.03744
  light : 0.19243 ≤ √(G.A G.p) ∧ √(G.A G.p) ≤ 0.19350
  width : F.width ≤ 0.392
  speed : 0.037 ≤ F.ω ∧ F.ω ≤ 0.03707
  time : 0.81639 ≤ F.clock ∧ F.clock ≤ 0.81659

theorem periods (z : F.Window) :
    (32.77 < F.longer ∧ F.longer < 33.03) ∧ (22.24 < F.shorter ∧ F.shorter < 22.37) := by
  have e := mul_le_mul pi_gt_d4.le z.time.1 (by norm_num) pi_pos.le
  have b := mul_le_mul pi_lt_d4.le z.time.2 F.clock_pos.le (by norm_num)
  have a := add_pos (sqrt_pos.mpr (G.rising _ G.hp.le)) F.omega_pos
  rw [longer,shorter,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr F.slower),
    div_lt_iff₀ (sub_pos.mpr F.slower),lt_div_iff₀ a,div_lt_iff₀ a]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [z.light,z.speed,e,b]

theorem early (z : F.Window) (h : d ∈ Icc 0 (2*π)) (k : 1 ≤ n) :
    (30.84 < F.withMotion d n ∧ F.withMotion d n < 33.03) ∧
    (20.97 < F.against d n ∧ F.against d n < 22.37) := by
  obtain ⟨p,q⟩ := F.delays h
  have m := F.periods z
  have l : (1 : ℝ) ≤ n := by exact_mod_cast k
  refine ⟨⟨?_,(p.1 n).2.trans m.1.2⟩,⟨?_,(q.1 n).2.trans m.2.2⟩⟩
  · exact F.co.floor (t:=0.20331) (K:=1) le_rfl
      (by change -F.ω ≤ _; linarith only [z.speed]) z.peak z.width z.time.1 z.speed.1
      h.1 l (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact F.counter.floor (t:=0.20748) (K:=1.2) (by norm_num)
      (by change - -F.ω ≤ _; linarith only [z.speed,z.light]) z.peak z.width z.time.1
      (neg_le_neg z.speed.2) (sub_nonneg.mpr h.2) l (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

theorem late (z : F.Window) (h : d ∈ Icc 0 (2*π)) (k : 3 ≤ n) :
    (32.54 < F.withMotion d n ∧ F.withMotion d n < 33.03) ∧
    (22.09 < F.against d n ∧ F.against d n < 22.37) := by
  obtain ⟨p,q⟩ := F.delays h
  have m := F.periods z
  have l : (3 : ℝ) ≤ n := by exact_mod_cast k
  refine ⟨⟨?_,(p.1 n).2.trans m.1.2⟩,⟨?_,(q.1 n).2.trans m.2.2⟩⟩
  · exact F.co.floor (t:=0.19461) (K:=1) le_rfl
      (by change -F.ω ≤ _; linarith only [z.speed]) z.peak z.width z.time.1 z.speed.1
      h.1 l (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact F.counter.floor (t:=0.19510) (K:=1.2) (by norm_num)
      (by change - -F.ω ≤ _; linarith only [z.speed,z.light]) z.peak z.width z.time.1
      (neg_le_neg z.speed.2) (sub_nonneg.mpr h.2) l (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

end Flash
end
end Theory.EventGeometry.Spherical.Optics
