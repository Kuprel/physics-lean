import math.EventAreaFloor
import math.EventSurveyPrecision

/-!
# A horizon area certificate with uncertain inputs

Two small boxes of decoded clock data suffice. There is no light
reading, orbital radius or mass in the certificate. The interval
assumes the dominant energy inequalities for this metric family.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

theorem areaLimit_mono {a b q r : ℝ} (k : 0 < b) (h : b ≤ a) (d : r ≤ q) (u : q ≤ 1) :
    areaLimit a q ≤ areaLimit b r := by
  have l := sub_nonneg.mpr u
  have m := sub_nonneg.mpr (d.trans u)
  have e := k.trans_le h
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l (sub_le_sub_left d 1) 3)
      (show (0:ℝ) ≤ 4 by norm_num)) (show 0 ≤ 27*a by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left h (by norm_num)))

namespace Window

theorem Covers.bounds {w : Window} {p : Snapshot} (h : w.Covers p)
    (a : w.a.Pos) (b : w.q.hi ≤ 1) :
    areaLimit w.a.hi w.q.hi ≤ size p ∧ size p ≤ areaLimit w.a.lo w.q.lo :=
  ⟨areaLimit_mono (h.1.positive a) h.1.2 h.2.2 b,
   areaLimit_mono a h.1.1 h.2.1 (h.2.2.trans b)⟩

end Window

end
end Theory.EventGeometry.Spherical
