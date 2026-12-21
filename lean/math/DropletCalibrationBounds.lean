import math.DropletTolerance

/-!
# Stability of the two parity chains under independent calibration

Use a dilation to absorb the order-two gain. The two order-three
readings then control the relative scale of the even and odd chains.
The tolerances refer to powers, not their square roots.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {u a b c d : ℝ}

theorem odd_start (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (r : within (1/1000) c b) (s : within (201/100000) d a)
    (g : within (1/1000) (u*c) a) (h : within (1/1000) (u*d) b) :
    within (3/1000) b a := by
  have l : (1-1/1000)*(1-201/100000)*a^2 ≤ (1+1/1000)^2*b^2 := by
    linarith only [mul_le_mul_of_nonneg_right s.1 ha.le,
      mul_le_mul_of_nonneg_right g.1 hd.le,mul_le_mul_of_nonneg_right h.2 hc.le,
      mul_le_mul_of_nonneg_right r.2 hb.le]
  have v : (1-1/1000)^2*b^2 ≤ (1+1/1000)*(1+201/100000)*a^2 := by
    linarith only [mul_le_mul_of_nonneg_right s.2 ha.le,
      mul_le_mul_of_nonneg_right g.2 hd.le,mul_le_mul_of_nonneg_right h.1 hc.le,
      mul_le_mul_of_nonneg_right r.1 hb.le]
  constructor
  · by_contra! p
    have y := mul_self_lt_mul_self hb.le p
    linarith only [l,y,sq_nonneg a]
  by_contra! p
  have y := mul_self_lt_mul_self (by positivity) p
  linarith only [v,y,sq_nonneg a]

theorem bounded_chain {r : ℕ → ℝ} (p : ∀ i ≤ 7, i ≠ 6 → 0 < r i)
    (e0 : within (1/1000) (r 2) (r 0)) (e1 : within (1/1000) (r 3) (r 1))
    (e2 : within (1/1000) (r 4) (r 2)) (e3 : within (1/1000) (r 5) (r 3))
    (e5 : within (1/1000) (r 7) (r 5))
    (g0 : within (1/1000) (u*r 3) (r 0)) (g1 : within (1/1000) (u*r 4) (r 1)) :
    ∀ i ≤ 7, i ≠ 6 → within (7/1000) (r i) (r 0) := by
  have x := p 0 (by decide) (by decide)
  have y : within (201/100000) (r 4) (r 0) := by
    constructor <;> linarith only [x,e0.1,e0.2,e2.1,e2.2]
  have z := odd_start x (p 1 (by decide) (by decide)) (p 3 (by decide) (by decide))
    (p 4 (by decide) (by decide)) e1 y g0 g1
  intro i hi ne
  interval_cases i
  · constructor <;> linarith only [x]
  · exact z.mono x.le (by norm_num)
  · exact e0.mono x.le (by norm_num)
  · constructor <;> linarith only [x,z.1,z.2,e1.1,e1.2]
  · exact y.mono x.le (by norm_num)
  · constructor <;> linarith only [x,z.1,z.2,e1.1,e1.2,e3.1,e3.2]
  · exact (ne rfl).elim
  constructor <;> linarith only [x,z.1,z.2,e1.1,e1.2,e3.1,e3.2,e5.1,e5.2]

end
end Theory.Droplet.MomentFit
