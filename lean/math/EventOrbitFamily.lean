import Mathlib
import math.Irreducible

/-!
# Profiles for a prescribed circular experiment

Use u = √(x/s), where s is a free squared orbital radius. The
coefficients b, c and k are positive. The condition 3 b < c is
a convenient sufficient condition for strict concavity. The
functions a and j below are derivatives with respect to x.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Filter Topology

structure Family where
  s : ℝ
  k : ℝ
  b : ℝ
  c : ℝ
  hs : 0 < s
  hk : 0 < k
  hb : 0 < b
  margin : 3*b < c

namespace Family
variable (m : Family)

theorem hc : 0 < m.c := lt_trans (mul_pos (by norm_num) m.hb) m.margin

def u (x : ℝ) := √(x/m.s)
def f (u : ℝ) := 1-m.c/u-m.b*u^2/(u+m.k)^3
def a (u : ℝ) := (m.c/u^3 + m.b*(u-2*m.k)/(u+m.k)^4)/(2*m.s)
def j (u : ℝ) := (-3*m.c/u^5 + 3*m.b*(3*m.k-u)/(u*(u+m.k)^5))/(4*m.s^2)
def q (u : ℝ) := m.f u - m.s*u^2*m.a u

theorem pos {x : ℝ} (v : 0 < x) : 0 < m.u x := sqrt_pos.mpr (div_pos v m.hs)

theorem at_param {v : ℝ} (h : 0 ≤ v) : m.u (m.s*v^2) = v := by
  rw [u,mul_div_cancel_left₀ _ m.hs.ne',sqrt_sq h]

theorem param {x : ℝ} (h : 0 < x) : m.s * m.u x^2 = x := by
  rw [u,sq_sqrt (div_pos h m.hs).le,mul_div_cancel₀ _ m.hs.ne']

theorem coord {x : ℝ} (h : 0 < x) : HasDerivAt m.u (1/(2*m.s*m.u x)) x := by
  have p := m.hs
  apply (((hasDerivAt_id' x).div_const m.s).sqrt (div_pos h p).ne').congr_deriv
  unfold u
  field_simp

theorem first {v : ℝ} (h : 0 < v) : HasDerivAt m.f (2*m.s*v*m.a v) v := by
  have p := m.hs
  have k := m.hk
  have d := hasDerivAt_id' v
  have e := (hasDerivAt_const v m.c).div d h.ne'
  have w := ((d.pow 2).const_mul m.b).div ((d.add_const m.k).pow 3)
    (show (v+m.k)^3 ≠ 0 by positivity)
  apply ((e.const_sub 1).sub w).congr_deriv
  norm_num [a]
  field_simp
  ring

theorem second {v : ℝ} (h : 0 < v) : HasDerivAt m.a (2*m.s*v*m.j v) v := by
  have p := m.hs
  have k := m.hk
  have d := hasDerivAt_id' v
  have e := (hasDerivAt_const v m.c).div (d.pow 3) (show v^3 ≠ 0 by positivity)
  have w := ((d.sub_const (2*m.k)).const_mul m.b).div ((d.add_const m.k).pow 4)
    (show (v+m.k)^4 ≠ 0 by positivity)
  apply ((e.add w).div_const (2*m.s)).congr_deriv
  norm_num [j]
  field_simp
  ring

theorem rising {v : ℝ} (h : 0 < v) : 0 < m.a v := by
  have k := m.hk
  have p := m.hb
  have w := mul_lt_mul_of_pos_right m.margin (show 0 < (v+m.k)^4 by positivity)
  unfold a
  apply div_pos _ (mul_pos (by norm_num) m.hs)
  field_simp
  linarith only [w,mul_pos p (show 0 < 4*v^4+10*m.k*v^3+18*m.k^2*v^2+12*m.k^3*v+3*m.k^4
    by positivity)]

theorem falling {v : ℝ} (h : 0 < v) : m.j v < 0 := by
  have k := m.hk
  have p := m.hb
  have w := mul_lt_mul_of_pos_right m.margin (show 0 < (v+m.k)^5 by positivity)
  unfold j
  apply div_neg_of_neg_of_pos _ (mul_pos (by norm_num) (sq_pos_of_pos m.hs))
  field_simp
  linarith only [w,mul_pos p (show 0 < 4*v^5+12*m.k*v^4+30*m.k^2*v^3+30*m.k^3*v^2+
    15*m.k^4*v+3*m.k^5 by positivity)]

theorem bounded {v : ℝ} (h : 0 < v) : m.f v ≤ 1 := by
  have k := m.hk
  have p := m.hb
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (div_pos m.hc h).le)

end Family
end
end Theory.EventGeometry.Spherical
