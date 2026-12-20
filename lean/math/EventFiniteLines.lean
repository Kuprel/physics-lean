import math.EventFinitePhase

/-!
# Tangent bounds from finitely many readings

Compare two candidate lines at an arbitrary nonnegative trial
position. One strict inequality, together with the order of the
stations, is enough to rule out an entire half-line for the
actual squared radius. The emission radii can be different.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F B : Flash G}

def power (F : Flash G) := spinRatio F ^ 2
def height (F : Flash G) (x : ℝ) := (G.label F.x + x)/power F

theorem above_one (F : Flash G) : 1 < power F := square F

theorem exact_line (F : Flash G) (x : ℝ) :
    height F x = G.line F.x x / G.A G.p := by
  have c := G.rising _ (G.hp.trans F.above).le
  rw [height,G.label_eq F.above.le,power,spinRatio,div_pow,sq_sqrt (G.rising _ G.hp.le).le,
    Flash.ω,sq_sqrt c.le,Exterior.line]
  field_simp

theorem exact_sky (F : Flash G) : F.shadow = G.label F.x/(F.x*(power F-1)) := by
  have c := G.rising _ (G.hp.trans F.above).le
  rw [Flash.shadow,G.label_eq F.above.le,power,spinRatio,div_pow,sq_sqrt (G.rising _ G.hp.le).le,
    Flash.ω,sq_sqrt c.le,div_sub_one c.ne']
  field_simp

structure Bounds where
  low : ℝ
  high : ℝ
  bottom : ℝ
  top : ℝ

def Bounds.fits (a : Bounds) (F : Flash G) : Prop :=
  G.label F.x ∈ Icc a.low a.high ∧ power F ∈ Ioo a.bottom a.top ∧ 1 ≤ a.bottom

/-- At the trial value, the highest line allowed by the first report
is still below the lowest line allowed by the second. -/
def below (a b : Bounds) (t : ℝ) : Prop :=
  0 ≤ t ∧ (a.high+t)*b.top < (b.low+t)*a.bottom

variable {a b : Bounds} {t : ℝ}

theorem compare (u : a.fits F) (v : b.fits B) (w : below a b t) :
    height F t < height B t := by
  have c := zero_lt_one.trans (above_one F)
  have d := zero_lt_one.trans (above_one B)
  have k := add_pos_of_pos_of_nonneg (G.label_pos F.above) w.1
  have g := add_le_add_left u.1.2 t
  have i : 0 < a.high+t := k.trans_le g
  have y := w.2
  have j : 0 < b.low+t :=
    pos_of_mul_pos_left ((mul_pos i (d.trans v.2.1.2)).trans y) (zero_le_one.trans u.2.2)
  rw [height,height,div_lt_div_iff₀ c d]
  exact lt_of_le_of_lt (mul_le_mul g v.2.1.2.le d.le i.le) (y.trans_le
    (mul_le_mul (add_le_add_left v.1.1 _) u.2.1.1.le (zero_le_one.trans u.2.2)
      (add_pos_of_pos_of_nonneg (G.label_pos B.above) w.1).le))

theorem order (u : a.fits F) (v : b.fits B) (w : a.high < b.low) : F.x < B.x :=
  (G.labels.lt_iff_lt F.above.le B.above.le).mp (u.1.2.trans_lt (w.trans_le v.1.1))

private theorem difference (k : F.x < B.x) {s t : ℝ} (m : s ≤ t) :
    G.line F.x s-G.line B.x s ≤ G.line F.x t-G.line B.x t := by
  have d := G.anti (G.hp.trans F.above).le (G.hp.trans B.above).le k
  unfold Exterior.line
  linarith only [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr d.le)]

theorem inner (u : a.fits F) (v : b.fits B) (w : a.high < b.low)
    (z : below a b t) : t < B.x := by
  have k := order u v w
  have m := compare u v z
  rw [exact_line,exact_line,div_lt_div_iff_of_pos_right (G.rising _ G.hp.le)] at m
  by_contra! f
  have y := difference k f
  rw [G.contact] at y
  linarith only [y,m,(G.strict_support (G.hp.trans F.above).le k).1]

theorem outer (u : a.fits F) (v : b.fits B) (w : a.high < b.low)
    (z : below b a t) : F.x < t := by
  have k := order u v w
  have m := compare v u z
  rw [exact_line,exact_line,div_lt_div_iff_of_pos_right (G.rising _ G.hp.le)] at m
  by_contra! f
  have y := difference k f
  rw [G.contact] at y
  linarith only [y,m,(G.strict_support (G.hp.trans F.above).le k).2]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
