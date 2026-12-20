import math.EventFiniteLines

/-!
# Three finite reports bound a radius, a lapse and a shadow

Each report refers to only two gates. The first pair fixes both
a phase and a local scale. The second pair supplies one phase.
The unknown squared radii, pulse locations and metric coefficients
are absent from all numerical tests.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {a b c : Bounds} {l u : ℝ}

def Reading.band (r : Reading) (i j : ℝ) : Bounds := ⟨r.zlo,r.zhi,i,j⟩

/-- Realizability is existential. Intervening probabilities are
unconstrained by the observation. -/
def Reading.seen (r : Reading) (U : Factor G) (F : Flash G) :=
  ∃ p : Pairs, Recorded p U F 0 ∧ r.contains p

theorem Reading.recovers {r : Reading} (h : r.seen U B) (d : r.test l u) :
    (r.band l u).fits B := by
  obtain ⟨p,k,f⟩ := h
  refine ⟨?_,rate k f d,d.2.2.2.1⟩
  rw [G.label_eq B.above.le,← k.tag]
  exact f.2.2

def separates (a b c : Bounds) (l u : ℝ) :=
  a.high < b.low ∧ b.high < c.low ∧ below a b l ∧ below c b u

theorem interval (ha : a.fits A) (hb : b.fits B) (hc : c.fits C)
    (w : separates a b c l u) :
    A.x < B.x ∧ B.x < C.x ∧ B.x ∈ Ioo l u :=
  ⟨order ha hb w.1,order hb hc w.2.1,
    inner ha hb w.1 w.2.2.1,outer hb hc w.2.1 w.2.2.2⟩

theorem lapse (v : b.fits B) (t : B.x ∈ Ioo l u)
    (h : 0 < l) :
    G.F B.x/G.A G.p ∈ Ioo ((b.low+l)/b.top) ((b.high+u)/b.bottom) := by
  have m := zero_lt_one.trans (above_one B)
  have n := G.label_pos B.above
  have k := h.trans t.1
  rw [← G.contact B.x,← exact_line B,height]
  constructor
  · exact lt_of_lt_of_le (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt v.1.1 t.1)
      (m.trans v.2.1.2)) (div_le_div_of_nonneg_left (by positivity) m v.2.1.2.le)
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
      (zero_lt_one.trans_le v.2.2) v.2.1.1.le)
      (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt v.1.2 t.2) (zero_lt_one.trans_le v.2.2))

theorem opening (v : b.fits B) (t : B.x ∈ Ioo l u)
    (y : 0 < b.low) (h : 0 < l) (k : 1 < b.bottom) :
    B.shadow ∈ Ioo (b.low/(u*(b.top-1))) (b.high/(l*(b.bottom-1))) := by
  have m := above_one B
  have n := G.label_pos B.above
  have z := h.trans t.1
  have d := mul_pos z (sub_pos.mpr m)
  rw [exact_sky]
  constructor
  · refine lt_of_lt_of_le (div_lt_div_of_pos_left y d ?_) (div_le_div_of_nonneg_right v.1.1 d.le)
    exact lt_trans (mul_lt_mul_of_pos_right t.2 (sub_pos.mpr m))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right v.2.1.2 1) (z.trans t.2))
  · refine lt_of_lt_of_le (div_lt_div_of_pos_left n (mul_pos h (sub_pos.mpr k)) ?_)
      (div_le_div_of_nonneg_right v.1.2 (mul_pos h (sub_pos.mpr k)).le)
    exact lt_trans (mul_lt_mul_of_pos_right t.1 (sub_pos.mpr k))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right v.2.1.1 1) z)

theorem forecast (ha : a.fits A) (hb : b.fits B) (hc : c.fits C)
    (w : separates a b c l u) (h : 0 < l) (y : 0 < b.low) (k : 1 < b.bottom) :
    A.x < B.x ∧ B.x < C.x ∧ B.x ∈ Ioo l u ∧
    G.F B.x/G.A G.p ∈ Ioo ((b.low+l)/b.top) ((b.high+u)/b.bottom) ∧
    B.shadow ∈ Ioo (b.low/(u*(b.top-1))) (b.high/(l*(b.bottom-1))) := by
  obtain ⟨r,s,t⟩ := interval ha hb hc w
  exact ⟨r,s,t,lapse hb t h,opening hb t y h k⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
