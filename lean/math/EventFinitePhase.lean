import math.EventPhasePrecision
import math.EventVerticalLabel

/-!
# Finite interval data from two gaps

The first phase needs only a lower bound. The second phase uses
an interval. A quadratic in the squared rate rejects every trial
between 1 and a chosen lower bound if both endpoint values are
positive. The vertical tide is used only at the first gap.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

/-- All phases are fractions of one turn. The label is the inverse
squared vertical frequency in the specified probe units. -/
structure Reading where
  j : ℕ
  first : ℝ
  lo : ℝ
  hi : ℝ
  zlo : ℝ
  zhi : ℝ

def Reading.contains (a : Reading) (p : Pairs) :=
  a.first ≤ firstTurn p ∧ portion p a.j ∈ Icc a.lo a.hi ∧ label p ∈ Icc a.zlo a.zhi

def residual (x y : ℝ) (j : ℕ) (v : ℝ) :=
  4*v*x^2*((1-y)^2-v*y^2)*j^2 - ((1-x)^2-v*x^2)^2

def Reading.test (a : Reading) (l u : ℝ) : Prop :=
  0 < a.first ∧ 0 < a.lo ∧ a.hi ≤ 1 ∧ 1 ≤ l ∧
  0 < residual a.first a.hi a.j 1 ∧ 0 < residual a.first a.hi a.j l ∧
  ((1-a.lo)/a.lo)^2 ≤ u

private theorem between {x y l v : ℝ} {j : ℕ} (w : 1 < v) (b : v ≤ l)
    (p : 0 < residual x y j 1) (q : 0 < residual x y j l) :
    0 < residual x y j v := by
  have c := sub_pos.mpr w
  have d := sub_nonneg.mpr b
  have k := sub_pos.mpr (w.trans_le b)
  have s := mul_nonneg (mul_nonneg c.le d)
    (show 0 ≤ 4*x^2*y^2*(j:ℝ)^2+x^4 by positivity)
  apply pos_of_mul_pos_right _ k.le
  unfold residual at *
  linarith only [mul_pos c q,mul_nonneg d p.le,mul_nonneg k.le s]

theorem square (F : Flash G) : 1 < spinRatio F ^ 2 := by
  nlinarith only [faster F]

theorem constraint (h : Recorded p U F 0) {x y : ℝ} {j : ℕ}
    (e : 0 < x) (a : x ≤ firstTurn p) (b : portion p j ≤ y) (t : y ≤ 1) :
    residual x y j (spinRatio F ^ 2) ≤ 0 := by
  have m := zero_lt_one.trans (faster F)
  have d := mul_le_mul_of_nonneg_left a m.le
  have w : firstTurn p < 1/2 := h.half 0
  have z := pow_le_pow_left₀ (show 0 ≤ 1-firstTurn p by linarith only [w])
    (sub_le_sub_left a 1) 2
  have r := pow_le_pow_left₀ (by positivity) d 2
  have s := nonneg U F
  have k : 2*(spinRatio F*x)*missing U F ≤ (1-x)^2-spinRatio F ^ 2*x^2 := by
    linarith only [z,r,h.first_budget,mul_le_mul_of_nonneg_right d s]
  have i := pow_le_pow_left₀ (by positivity) k 2
  have f := pow_le_pow_left₀ (sub_nonneg.mpr t) (sub_le_sub_left b 1) 2
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.portion_pos j).le b 2)
    (sq_nonneg (spinRatio F))
  have u : (1-y)^2-spinRatio F ^ 2*y^2 ≤ (1-portion p j)^2-(spinRatio F*portion p j)^2 := by
    linarith only [f,g]
  have c := (mul_le_mul_of_nonneg_right u (sq_nonneg (j:ℝ))).trans (h.rate_error j)
  rw [residual]
  linarith only [i,mul_le_mul_of_nonneg_left c (sq_nonneg (2*(spinRatio F*x)))]

theorem rate (h : Recorded p U F 0) {a : Reading} {l u : ℝ} (k : a.contains p)
    (d : a.test l u) :
    spinRatio F ^ 2 ∈ Ioo l u := by
  obtain ⟨v,w,t,_,e,f,g⟩ := d
  obtain ⟨r,⟨b,c⟩,_⟩ := k
  constructor
  · by_contra! j
    exact (constraint h v r c t).not_gt (between (square F) j e f)
  · have z := h.estimate a.j
    have m := h.portion_pos a.j
    have y : upper p a.j ≤ (1-a.lo)/a.lo := by
      rw [upper,div_le_div_iff₀ m w]
      linarith only [b]
    exact (pow_lt_pow_left₀ (z.trans_le y) (zero_lt_one.trans (faster F)).le
      (show 2 ≠ 0 by decide)).trans_le g

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
