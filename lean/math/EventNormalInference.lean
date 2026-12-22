import math.EventNormalCrossing
import math.EventSurveyDecision

/-!
# Two raw probabilities predict an angular threshold

Two complete reference clocks force the vacuum law. The additional
laboratory supplies two numbers on an axis perpendicular to its orbit.
It need not supply a full table or pass the transfer invertibility test.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution Coupled

namespace Normal

def curve (v q : ℝ) := areaLimit (v*q) q

theorem curve_anti {v q r : ℝ} (a : 0 < v) (p : 0 < q) (k : q < r) (h : r < 1) :
    curve v r < curve v q := by
  have u := p.trans k
  have b := sub_pos.mpr h
  have s : 1-r < 1-q := by linarith
  have l := sub_pos.mpr (k.trans h)
  have e := pow_lt_pow_left₀ s b.le (by decide : 3 ≠ 0)
  unfold curve areaLimit
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left e (by norm_num : (0:ℝ) < 4))
    (by positivity : 0 < 27*(v*r))).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.le a.le) (by norm_num)))

theorem curve_injective {v q r : ℝ} (a : 0 < v) (p : 0 < q) (k : q < 1)
    (u : 0 < r) (l : r < 1) (e : curve v q = curve v r) : q = r := by
  rcases lt_trichotomy q r with h|h|h
  · exact ((curve_anti a p h l).ne e.symm).elim
  · exact h
  · exact ((curve_anti a u h k).ne e).elim

end Normal

namespace Exterior
variable (G : Exterior) {x : ℝ}

theorem vertical_eq (a : G.p < x) : (G.site x a).vertical * G.Q x = G.A x := by
  rw [Site.vertical,G.site_q a,div_mul_cancel₀ _ (G.intercept_pos a).ne']
  rfl

theorem normal_size (a : G.p < x) :
    Normal.curve (G.site x a).vertical (G.Q x) = G.upper x := by
  rw [Normal.curve,G.vertical_eq,upper]

theorem normal_orbit (n : G.Dominant) (h : G.h = 4) (d : G.D G.h = 0)
    (a : G.p < x) (w : (G.site x a).vertical = 1/486) :
    x = 81 ∧ G.Q x = 2/3 ∧ G.A x = 1/729 ∧
      Cap (G.Pass x (G.site x a).rider) (3/13) := by
  have z := G.zero_everywhere n le_rfl d (G.hp.trans a).le
  have s := (G.saturates n a).mpr z
  have q : G.Q x = 2/3 := by
    apply Normal.curve_injective (by norm_num : (0:ℝ) < 1/486) (G.intercept_pos a)
      (G.intercept_lt a) (by norm_num) (by norm_num)
    rw [← w,G.normal_size,upper,← s,h,w]
    norm_num [Normal.curve,areaLimit]
  have y := G.vertical_eq a
  rw [w,q] at y
  have b : G.A x = 1/729 := by linarith only [y]
  have r := G.density_identity x
  rw [z,q,b] at r
  have t : x = 81 := by linarith only [r]
  refine ⟨t,q,b,?_⟩
  have m := G.moving a
  have l := (G.at_saturation n a s).2.2
  rw [q,b,l,h] at m
  convert m using 1
  rw [t]
  norm_num

end Exterior

end
end Theory.EventGeometry.Spherical
