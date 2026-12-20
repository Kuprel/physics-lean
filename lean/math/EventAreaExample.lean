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

namespace Forty
variable {p q : Snapshot}

theorem area_test (a : first.mid.Covers p) (b : second.mid.Covers q) :
    slope q < slope p ∧ Above p q 3.958 ∧ size p < 4.000641 := by
  have m := a.bounds (by norm_num [first,Window.around,Band.Pos,Band.relative,err])
    (by norm_num [first,Window.around,Band.relative,err])
  have n := b.bounds (by norm_num [second,Window.around,Band.Pos,Band.relative,err])
    (by norm_num [second,Window.around,Band.relative,err])
  have v := a.1
  have w := b.1
  norm_num [first,second,Window.around,Band.Holds,Band.relative,err,areaLimit] at m n v w
  have l : 3.99936 < size p := by linarith only [m]
  have u : size q < 4.001601 := by linarith only [n]
  have s : 0.00405 < slope p-slope q := by linarith only [v,w]
  have d : slope q < slope p := by linarith only [s]
  have k : spread p q < 0.554 := by
    rw [spread,div_lt_iff₀ (sub_pos.mpr d)]
    linarith only [s,u,l]
  refine ⟨d,?_,by linarith only [m]⟩
  rw [Above]
  have o : 0 < slope p+0.276/3.958 := by linarith only [v]
  linarith only [v,l,mul_lt_mul_of_pos_left k o]

end Forty

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

include f in
theorem forty_area (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j)) :
    4*π*3.958 < G.area ∧ G.area < 4*π*4.000641 := by
  obtain ⟨s,k,h⟩ := Forty.area_test a b
  have e := f.area_interval n s k
  exact ⟨e.1,e.2.trans_lt (mul_lt_mul_of_pos_left h (by positivity))⟩

end Fits
end
end Theory.EventGeometry.Spherical
