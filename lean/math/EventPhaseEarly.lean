import math.EventPhasePrecision
import math.EventTwoPairs

/-!
# The fourth gap can replace the tenth

A slightly tighter cut on the later phase allows a much earlier
test. A single quadratic in the squared angular rate excludes all
values up through 3.1². Only the first and fourth pairs enter.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def early (p : Pairs) := π/3 ≤ turn p 0 ∧ 1.499 < turn p 3 ∧ turn p 3 ≤ 0.481*π

private theorem impossible {v : ℝ} (a : 1 ≤ v) (b : v ≤ 3.1^2) :
    (25-v)^2 < 144*v*(9*((1-0.2405)^2-v*0.2405^2)) := by
  linarith only [a,b,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem cost_limit (a : π/3 ≤ turn p 0) :
    12*spinRatio F*missing U F ≤ 25-spinRatio F^2 := by
  have u : 1/6 ≤ firstTurn p := by rw [firstTurn,le_div_iff₀ (by positivity)]; linarith
  have w : firstTurn p < 1/2 := h.half 0
  have k := zero_lt_one.trans (faster F)
  have d := mul_le_mul_of_nonneg_left u k.le
  have c := pow_le_pow_left₀ (show 0 ≤ 1-firstTurn p by linarith)
      (sub_le_sub_left u 1) 2
  have g := pow_le_pow_left₀ (by positivity) d 2
  linarith only [c,g,h.first_budget,mul_le_mul_of_nonneg_right d (nonneg U F)]

theorem quick (a : early p) : 3.1 < spinRatio F ∧ spinRatio F < 3.2 ∧ Window U F 3 := by
  obtain ⟨d,m,k⟩ := a
  have x := faster F
  have y := h.portion_pos 3
  have c : portion p 3 ≤ 0.2405 := by
    rw [portion,div_le_iff₀ (by positivity)]
    linarith only [k]
  have l : 3.1 < spinRatio F := by
    by_contra! u
    have z := impossible (v:=spinRatio F ^ 2)
      (by nlinarith only [x]) (pow_le_pow_left₀ (by linarith only [x]) u 2)
    have j := nonneg U F
    have b := pow_le_pow_left₀ (show 0 ≤ 12*spinRatio F*missing U F by
      have : 0 < spinRatio F := by linarith only [x]
      positivity) (h.cost_limit d) 2
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 1-0.2405 by norm_num) (sub_le_sub_left c 1) 2
    have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le c 2) (sq_nonneg (spinRatio F))
    have s := h.rate_error 3
    push_cast at s
    have g : 9*((1-0.2405)^2-spinRatio F ^ 2*0.2405^2) ≤ missing U F ^ 2 := by
      linarith only [q,r,s]
    linarith only [b,z,mul_le_mul_of_nonneg_left g (sq_nonneg (12*spinRatio F))]
  refine ⟨l,?_,h.window (by linarith only [l]) (by decide) m⟩
  linarith only [h.below 3,pi_lt_d4,
    mul_lt_mul_of_pos_left m (by linarith only [l] : 0 < 1+spinRatio F)]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
