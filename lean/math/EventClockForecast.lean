import math.EventClockLocations
import math.EventSurveyPrecision

/-!
# Light from two uncertain tables and the source inequalities

The effective area at the photon sphere and the density at the two
orbits admit bounds with the same inputs as the area certificate.
Eliminate both unknown clock radii from the optical formula.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

def Band.point (x : ℝ) : Band := ⟨x,x⟩

theorem Band.holds_point (x : ℝ) : (Band.point x).Holds x := ⟨le_rfl,le_rfl⟩

def Window.optic (w : Window) (d b : Band) :=
  (w.q.times (((Band.point 3).times w.a).plus d)).ratio
    (((Band.point 1).minus w.q).times (b.minus w.a))

def Window.Clear (w : Window) (d b : Band) :=
  w.a.Pos ∧ w.q.Pos ∧ w.q.hi < 1 ∧ 0 ≤ d.lo ∧ (b.minus w.a).Pos

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
    {i j : E} {r k : ℝ} {b d : Band}

def density (i : E) := G.D (f.x i) / f.x i

theorem density_range (n : G.Dominant) (v : slope (P j) < slope (P i))
    (p : 0 < r) (h : r ≤ f.x i) (y : spread (P i) (P j) ≤ k) :
    let D : Band := ⟨0,3*k/(4*r^3)⟩
    D.Holds (f.density i) ∧ D.Holds (f.density j) := by
  obtain ⟨a,c⟩ := f.trial_pair n v p h
  have nonneg (u : E) : 0 ≤ f.density u :=
    div_nonneg (n.1.1 _ (f.inside u)) (G.hh.trans_le (f.inside u)).le
  refine ⟨⟨nonneg _,?_⟩,⟨nonneg _,?_⟩⟩
  · have e := div_le_div_of_nonneg_left (n.1.1 _ (f.inside i)) p h
    refine e.trans ?_
    change G.D (f.x i)/r ≤ 3*k/(4*r^3)
    field_simp
    linarith only [a,y]
  · change G.D (f.x j)/f.x j ≤ 3*k/(4*r^3)
    rw [le_div_iff₀ (by positivity)]
    linarith only [c,y]

include f in
theorem peak_range (n : G.Nonnegative) (i : E) :
    4/(27*size (P i)) ≤ G.A G.p ∧ G.A G.p ≤ 4/(27*G.h) := by
  obtain ⟨m,y⟩ := G.peak_bounds n (f.outer i)
  rw [← f.size_eq i] at y
  have s := G.hh.trans_le (m.trans y)
  have v := G.rising _ G.hp.le
  rw [le_div_iff₀ (by positivity)] at m
  rw [div_le_iff₀ (by positivity)] at y
  have z := G.hh
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith only [m,y]

theorem optical_density (i : E) : f.signal i =
    intercept (P i) * (3*slope (P i) + f.density i) /
    ((1-intercept (P i))*(G.A G.p-slope (P i))) := by
  have p := G.p_pos.trans (f.outer i)
  have q : 0 < 1-intercept (P i) := by rw [f.intercept_eq]; exact sub_pos.mpr (G.intercept_lt (f.outer i))
  have k := sub_pos.mpr (f.above i)
  rw [signal,angular,density,f.density_eq]
  field_simp
  ring

theorem optical_band {w : Window} (a : w.Covers (P i))
    (e : d.Holds (f.density i)) (u : b.Holds (G.A G.p)) (c : w.Clear d b) :
    (w.optic d b).Holds (f.signal i) := by
  obtain ⟨h,g,l,r,k⟩ := c
  have one : ((Band.point 1).minus w.q).Pos := sub_pos.mpr l
  have t : (Band.point 3).Pos := by norm_num [Band.point,Band.Pos]
  have o : (((Band.point 3).times w.a).plus d).Pos := add_pos_of_pos_of_nonneg (t.product h) r
  have j := ((Band.holds_point 3).mul a.1 t h).add e
  have y := ((Band.holds_point 1).sub a.2).mul (u.sub a.1) one k
  rw [f.optical_density]
  exact (a.2.mul j g o).div y (g.product o) (one.product k)

end Fits
end
end Theory.EventGeometry.Spherical
