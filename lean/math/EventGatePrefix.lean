import math.EventGateSlope

/-!
# Moving both endpoints of an arrival interval

The average time per angle strictly increases if both endpoint
impacts increase, even when the two intervals overlap. Comparing
the prefix from the radial ray with the current gap gives a bound
on the full accumulated time with the initial offset included.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

namespace Travel
variable {G : Exterior} (T : Travel G) {u v a b q w : ℝ}

theorem slide (i : Valid G u) (j : Valid G v) (k : Valid G a) (l : Valid G b)
    (r : u < a) (s : v < b) (z : u < v)
    (h : q < v) (p : a < w)
    (x : T.duration v - T.duration u = q*(T.bend v-T.bend u))
    (y : T.duration b - T.duration a = w*(T.bend b-T.bend a)) :
    q < w := by
  obtain ⟨f,o,_⟩ := T.comparison j l s
  obtain ⟨g,_,m⟩ := T.comparison i k r
  have c := (T.comparison i l (z.trans s)).1
  apply lt_of_mul_lt_mul_right _ c.le
  linarith only [x,y,o,m,mul_lt_mul_of_pos_right h f,mul_lt_mul_of_pos_right p g]

end Travel

namespace Receiver
variable {G : Exterior} (R : Receiver G) {d : ℝ}

theorem angular_time (a : 0 ≤ d) (j : ℕ) :
    R.duration (R.head d (j+1)) - R.duration (R.head d j) =
      R.mean d j * (R.bend (R.head d (j+1))-R.bend (R.head d j)) := by
  rw [← R.advance_eq a j,mean,div_mul_cancel₀ _ (R.secant a j).1.ne']
  rfl

theorem initial_span (a : 0 ≤ d) (j : ℕ) :
    2*π*(R.arrival (lap d j)-R.duration 0) ≤ lap d j*R.gap d j := by
  let u := R.head d j
  have k := lap_nonneg a j
  have t : Valid G u := R.valid k
  obtain ⟨m,v,_⟩ := R.secant a j
  have h : R.duration u-R.duration 0 ≤ R.mean d j * R.bend u := by
    rcases t.1.eq_or_lt with y|y
    · rw [← y,R.straight,mul_zero,sub_self]
    obtain ⟨w,_,r⟩ := R.comparison (zero_valid G) t y
    rw [R.straight,sub_zero] at w r
    exact (r.trans (mul_lt_mul_of_pos_right v w)).le
  rw [mean,div_mul_eq_mul_div,le_div_iff₀ m,advance] at h
  have e : R.bend u - R.Ω*(R.duration u - R.duration 0) = lap d j := R.solves k
  change 2*π*(R.duration u-R.duration 0) ≤ _
  linarith only [h,congrArg (fun y => y*R.gap d j) e]

theorem through (a : 0 ≤ d) (j : ℕ) :
    2*π*(R.arrival (lap d (j+1))-R.duration 0) ≤ lap d (j+1)*R.gap d j := by
  have u := R.initial_span a j
  have v : R.arrival (lap d (j+1)) - R.arrival (lap d j) = R.gap d j := rfl
  have w := congrArg (fun z => z*R.gap d j) (lap_step d j)
  linarith only [u,w,congrArg (fun z => 2*π*z) v]

theorem head_strict (a : 0 ≤ d) (j : ℕ) : R.head d j < R.head d (j+1) :=
  (R.secant a j).2.1.trans (R.secant a j).2.2

end Receiver
end
end Theory.EventGeometry.Spherical.Optics
