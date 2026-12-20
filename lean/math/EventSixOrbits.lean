import math.EventTwoOrbits

/-!
# A finite prediction without a supplied radius or a vacuum law

Use two triples of clock records, ordered by decreasing slope.
One light reading at the middle orbit of the first triple gives
strict bounds on the squared angular sine at the middle orbit of
the second triple. All six clocks use a common kinetic scale.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Orbital

def ceiling (u i : Snapshot) (s : ℝ) :=
  slope i + (intercept i / s) / crossing u i

def floorPeak (i v : Snapshot) (s : ℝ) :=
  slope i + (intercept i / s) / crossing i v

def lowerLight (u i j z : Snapshot) (s : ℝ) :=
  intercept j / (crossing j z * (ceiling u i s - slope j))

def upperLight (i v w j : Snapshot) (s : ℝ) :=
  intercept j / (crossing w j * (floorPeak i v s - slope j))

private theorem interval {x y a b t r p l h m n : ℝ}
    (d : 0 < l) (e : l < x) (g : x < h)
    (u : 0 < m) (v : m < y) (k : y < n)
    (c : b < a) (f : a < p) (w : 0 < t) (z : 0 < r) :
    let s := t / (x*(p-a))
    r / (n * ((a+(t/s)/l)-b)) < r / (y*(p-b)) ∧
      r / (y*(p-b)) < r / (m * ((a+(t/s)/h)-b)) := by
  have o : 0 < x := d.trans e
  have i : 0 < y := u.trans v
  have j : 0 < h := o.trans g
  have q : 0 < p-a := sub_pos.mpr f
  have a1 : p < a+(x*(p-a))/l := by
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ d]
    linarith only [mul_lt_mul_of_pos_right e q]
  have a2 : a+(x*(p-a))/h < p := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ j]
    linarith only [mul_lt_mul_of_pos_right g q]
  have a3 : b < a+(x*(p-a))/h := c.trans (lt_add_of_pos_right _ (by positivity))
  dsimp only
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ w.ne']
  constructor
  · exact div_lt_div_of_pos_left z (mul_pos i (sub_pos.mpr (c.trans f)))
      ((mul_lt_mul_of_pos_right k (sub_pos.mpr (c.trans f))).trans
        (mul_lt_mul_of_pos_left (sub_lt_sub_right a1 b) (i.trans k)))
  · exact div_lt_div_of_pos_left z (mul_pos u (sub_pos.mpr a3))
      ((mul_lt_mul_of_pos_right v (sub_pos.mpr a3)).trans
        (mul_lt_mul_of_pos_left (sub_lt_sub_right a2 b) i))

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)

theorem six {u i v w j z : E}
    (a : slope (P i) < slope (P u)) (b : slope (P v) < slope (P i))
    (c : slope (P j) < slope (P w)) (d : slope (P z) < slope (P j))
    (e : slope (P j) < slope (P i)) :
    lowerLight (P u) (P i) (P j) (P z) (f.signal i) < f.signal j ∧
      f.signal j < upperLight (P i) (P v) (P w) (P j) (f.signal i) := by
  have h (k : E) : 0 < f.x k := G.p_pos.trans (f.outer k)
  have q (k : E) : 0 < intercept (P k) := by rw [f.intercept_eq]; exact G.intercept_pos (f.outer _)
  exact interval ((h u).trans (f.bracket a).1) (f.bracket a).2 (f.bracket b).1
    ((h w).trans (f.bracket c).1) (f.bracket c).2 (f.bracket d).1 e
      (f.above i) (q i) (q j)

end Fits
end
end Theory.EventGeometry.Spherical
