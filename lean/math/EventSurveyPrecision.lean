import math.EventSurveyExample
import math.EventAngularBands

/-!
# Sound interval propagation for an unknown spherical exterior

All intervals are stated in terms of clock data and a single optical
measurement. The interval rule can decline to certify a record. Whenever
it succeeds it encloses the result for every admissible fit meeting
these input intervals, even if their hidden radii and profiles differ.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Orbital Set Real

def Window.Covers (w : Window) (p : Snapshot) :=
  w.a.Holds (slope p) ∧ w.q.Holds (intercept p)

def Triple.Covers (t : Triple) (u i v : Snapshot) :=
  t.left.Covers u ∧ t.mid.Covers i ∧ t.right.Covers v

theorem Window.Covers.cut_bound {x y : Window} {u v : Snapshot}
    (a : x.Covers u) (b : y.Covers v) (e : x.Before y) :
    slope v < slope u ∧ (x.cut y).Holds (crossing u v) := by
  have r := a.1.sub b.1
  exact ⟨sub_pos.mp (r.positive e.2),(b.2.sub a.2).div r e.1 e.2⟩

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
  {u i v w j z : E} {t r : Triple} {s : Band}

theorem located (a : t.Covers (P u) (P i) (P v)) (h : t.Separated) :
    t.location.Holds (f.x i) := by
  obtain ⟨k,m,n⟩ := a
  have b := k.cut_bound m h.1
  have c := m.cut_bound n h.2.1
  exact ⟨b.2.1.trans (f.bracket b.1).2.le,(f.bracket c.1).1.le.trans c.2.2⟩

theorem peak_formula (i : E) :
    slope (P i) + intercept (P i) / (f.signal i * f.x i) = G.A G.p := by
  have x := G.p_pos.trans (f.outer i)
  have a := sub_pos.mpr (f.above i)
  have q : 0 < intercept (P i) := by rw [f.intercept_eq]; exact G.intercept_pos (f.outer i)
  rw [signal,angular]
  field_simp
  ring

theorem peak_bound (a : t.Covers (P u) (P i) (P v)) (h : t.Separated)
    (b : s.Holds (f.signal i)) (p : s.Pos) :
    (t.barrier s).Holds (G.A G.p) := by
  have d := b.mul (f.located a h) p h.2.2.1
  have e := a.2.1.2.div d h.2.2.2 (p.product h.2.2.1)
  rw [← f.peak_formula i]
  exact a.2.1.1.add e

theorem predict_band (a : t.Covers (P u) (P i) (P v))
    (b : r.Covers (P w) (P j) (P z)) (d : s.Holds (f.signal i)) (h : Ready t r s) :
    (forecastBand t r s).Holds (f.signal j) := by
  have v := h.2.1.2.2.1
  have k := h.2.2.2
  have n := (f.peak_bound a h.1 d h.2.2.1).sub b.2.1.1
  have m := (f.located b h.2.1).mul n v k
  exact b.2.1.2.div m h.2.1.2.2.2 (v.product k)

theorem forty_ppm
    (a : Forty.first.Covers (P u) (P i) (P v))
    (b : Forty.second.Covers (P w) (P j) (P z))
    (d : Forty.source.Holds (f.signal i)) :
    ∃ (axis : Sky) (α : ℝ), α ∈ Ioo (0:ℝ) (π/2) ∧ sin α^2 = f.signal j ∧
      (∀ y, f.sees j y ↔ cos α ≤ axis.dot y) ∧
      21.50 < degrees α ∧ degrees α < 22.94 := by
  obtain ⟨axis,α,p,q,m⟩ := f.observed j
  have c := f.predict_band a b d Forty.ready
  rw [← q] at c
  exact ⟨axis,α,p,q,m,Forty.degrees_bound p c⟩

end Fits
end
end Theory.EventGeometry.Spherical
