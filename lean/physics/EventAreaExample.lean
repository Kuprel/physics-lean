import math.EventAreaExample
import physics.EventSurveyPrecision

/-!
# A horizon area certificate with uncertain inputs

Two small boxes of decoded clock data suffice. There is no light
reading, orbital radius or mass in the certificate. The interval
assumes the dominant energy inequalities for this metric family.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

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
