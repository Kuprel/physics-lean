import Mathlib
import math.Irreducible

/-!
# Interval arithmetic for six circular records

Each record supplies one interval for the slope and one for the
intercept. All tests on the intervals can be run before using the
angle of the second orbit. A missing separation or a divisor interval
containing zero prevents this certificate.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section

structure Band where
  lo : ℝ
  hi : ℝ

namespace Band

def Holds (b : Band) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi
def Pos (b : Band) : Prop := 0 < b.lo
def plus (b c : Band) : Band := ⟨b.lo + c.lo,b.hi + c.hi⟩
def minus (b c : Band) : Band := ⟨b.lo - c.hi,b.hi - c.lo⟩
def times (b c : Band) : Band := ⟨b.lo * c.lo,b.hi * c.hi⟩
def ratio (b c : Band) : Band := ⟨b.lo / c.hi,b.hi / c.lo⟩
def relative (e x : ℝ) : Band := ⟨(1-e)*x,(1+e)*x⟩

variable {x y : ℝ} {b c : Band}

theorem Holds.positive (h : b.Holds x) (p : b.Pos) : 0 < x :=
  lt_of_lt_of_le p h.1

theorem Holds.add (a : b.Holds x) (d : c.Holds y) : (b.plus c).Holds (x+y) :=
  ⟨add_le_add a.1 d.1,add_le_add a.2 d.2⟩

theorem Holds.sub (a : b.Holds x) (d : c.Holds y) : (b.minus c).Holds (x-y) :=
  ⟨sub_le_sub a.1 d.2,sub_le_sub a.2 d.1⟩

theorem Holds.mul (a : b.Holds x) (d : c.Holds y) (p : b.Pos) (q : c.Pos) :
    (b.times c).Holds (x*y) :=
  ⟨mul_le_mul a.1 d.1 (le_of_lt q) (a.positive p).le,
   mul_le_mul a.2 d.2 (d.positive q).le ((a.positive p).le.trans a.2)⟩

theorem Holds.div (a : b.Holds x) (d : c.Holds y) (p : b.Pos) (q : c.Pos) :
    (b.ratio c).Holds (x/y) := by
  have u := a.positive p
  have v := d.positive q
  exact ⟨(div_le_div_of_nonneg_left (le_of_lt p) v d.2).trans
      (div_le_div_of_nonneg_right a.1 v.le),
    (div_le_div_of_nonneg_left u.le q d.1).trans
      (div_le_div_of_nonneg_right a.2 (le_of_lt q))⟩

theorem Pos.product (p : b.Pos) (q : c.Pos) : (b.times c).Pos := mul_pos p q

theorem relative_iff (e x y : ℝ) : (relative e x).Holds y ↔ |y-x| ≤ e*x := by
  simp only [relative,Holds,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

end Band

structure Window where
  a : Band
  q : Band

namespace Window

def around (e a q : ℝ) : Window := ⟨Band.relative e a,Band.relative e q⟩

def Before (w v : Window) : Prop :=
  (v.q.minus w.q).Pos ∧ (w.a.minus v.a).Pos

def cut (w v : Window) := (v.q.minus w.q).ratio (w.a.minus v.a)

end Window

structure Triple where
  left : Window
  mid : Window
  right : Window

namespace Triple

def location (t : Triple) : Band :=
  ⟨(t.left.cut t.mid).lo,(t.mid.cut t.right).hi⟩

def Separated (t : Triple) : Prop :=
  t.left.Before t.mid ∧ t.mid.Before t.right ∧ t.location.Pos ∧ t.mid.q.Pos

def barrier (t : Triple) (s : Band) :=
  t.mid.a.plus (t.mid.q.ratio (s.times t.location))

def angle (t : Triple) (b : Band) :=
  t.mid.q.ratio (t.location.times (b.minus t.mid.a))

end Triple

def Ready (t u : Triple) (s : Band) : Prop :=
  t.Separated ∧ u.Separated ∧ s.Pos ∧ ((t.barrier s).minus u.mid.a).Pos

def forecastBand (t u : Triple) (s : Band) := u.angle (t.barrier s)

end
end Theory.EventGeometry.Spherical
