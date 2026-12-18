import math.Scales

/-!
# Propagating input bounds through scale formulas

The gravitational factor enters the squared length and the squared
energy in opposite directions. The intervals below allow it to vary
without assuming any probability law or independence of the inputs.
-/
namespace Theory.Scales
open Real
noncomputable section

variable {G G₀ G₁ h h₀ h₁ c : ℝ}

/-- The extreme combinations are explicit. In particular there is no
need to approximate a square root before comparing two scales. -/
theorem scale_intervals (gpos : 0 < G₀) (g : G₀ ≤ G ∧ G ≤ G₁)
    (hpos : 0 < h₀) (action : h₀ < h ∧ h < h₁) (speed : 0 < c) :
    (G₀ * h₀ / c^3 < G * h / c^3 ∧ G * h / c^3 < G₁ * h₁ / c^3) ∧
    (h₀ * c^5 / G₁ < h * c^5 / G ∧ h * c^5 / G < h₁ * c^5 / G₀) ∧
    (h₀ * c / (2 * G₁) < h * c / (2 * G) ∧ h * c / (2 * G) < h₁ * c / (2 * G₀)) := by
  have pg := gpos.trans_le g.1
  have ph := hpos.trans action.1
  have ratio (u v : ℝ) (pu : 0 < u) (pv : 0 < v) :
      h₀ * u / (v * G₁) < h * u / (v * G) ∧ h * u / (v * G) < h₁ * u / (v * G₀) :=
    ⟨(div_le_div_of_nonneg_left (mul_pos hpos pu).le (mul_pos pv pg)
        (mul_le_mul_of_nonneg_left g.2 pv.le)).trans_lt
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right action.1 pu) (mul_pos pv pg)),
      (div_le_div_of_nonneg_left (mul_pos ph pu).le (mul_pos pv gpos)
        (mul_le_mul_of_nonneg_left g.1 pv.le)).trans_lt
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right action.2 pu) (mul_pos pv gpos))⟩
  refine ⟨⟨?_, ?_⟩, by simpa using ratio (c^5) 1 (by positivity) one_pos,
    ratio c 2 speed two_pos⟩
  · exact div_lt_div_of_pos_right ((mul_le_mul_of_nonneg_right g.1 hpos.le).trans_lt
      (mul_lt_mul_of_pos_left action.1 pg)) (by positivity)
  · exact div_lt_div_of_pos_right ((mul_lt_mul_of_pos_left action.2 pg).trans_le
      (mul_le_mul_of_nonneg_right g.2 (ph.trans action.2).le)) (by positivity)

/-- Widen an interval after a positive rescaling, e.g. at the crossing
of the two length formulas. -/
theorem scale_interval {x a b l u k : ℝ} (hk : 0 < k) (hx : a < x ∧ x < b)
    (low : l ≤ k * a) (high : k * b ≤ u) : l < k * x ∧ k * x < u :=
  ⟨low.trans_lt (mul_lt_mul_of_pos_left hx.1 hk),
    (mul_lt_mul_of_pos_left hx.2 hk).trans_le high⟩

/-- The denominator interval, with endpoints swapped, controls a squared
energy ratio. -/
theorem suppression_interval {P E a b l u : ℝ} (ha : 0 ≤ a)
    (p : a < P ∧ P < b) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (low : l * b < E^2) (high : E^2 < u * a) :
    l < E^2 / P ∧ E^2 / P < u := by
  have hp := ha.trans_lt p.1
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨(mul_le_mul_of_nonneg_left p.2.le hl).trans_lt low,
    high.trans_le (mul_le_mul_of_nonneg_left p.1.le hu)⟩

/-- A certified enclosure of a squared length suffices for a spherical
area budget. The numerical estimates for π and log 2 are theorems. -/
theorem sphere_interval {L R a b l u : ℝ} (ha : 0 ≤ a)
    (hL : a < L ∧ L < b) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (low : l * (b * 0.6931471808) < 3.14 * R^2)
    (high : 3.15 * R^2 < u * (a * 0.6931471803)) :
    l < π * R^2 / (L * log 2) ∧ π * R^2 / (L * log 2) < u := by
  have hp := ha.trans_lt hL.1
  have hd : 0 < L * log 2 := mul_pos hp (log_pos (by norm_num))
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  refine ⟨lt_of_le_of_lt ?_ (low.trans_le (mul_le_mul_of_nonneg_right pi_gt_d2.le (sq_nonneg R))),
    ((mul_le_mul_of_nonneg_right pi_lt_d2.le (sq_nonneg R)).trans_lt high).trans_le ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul hL.2.le log_two_lt_d9.le (log_pos (by norm_num)).le (hp.trans hL.2).le) hl
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul hL.1.le log_two_gt_d9.le (by norm_num) hp.le) hu

end
end Theory.Scales
