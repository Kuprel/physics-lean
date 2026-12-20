import math.EventSphericalSurvey

/-!
# A test with only two records

Dense coverage is unnecessary for this comparison. The product
of the recovered intercept with the squared cotangent of the
shadow radius increases strictly with the intercept. Neither
the absolute unit of time nor the critical radius enters the test.
-/

namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital

def optical (p : Snapshot) (s : ℝ) := intercept p/s - intercept p

def limit (u v : Snapshot) (s : ℝ) :=
  intercept v * s / (intercept u + (intercept v - intercept u)*s)

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E}

include f in
theorem ordered_intercepts : intercept (P i) < intercept (P j) ↔ slope (P j) < slope (P i) := by
  have dir (a b : E) (k : slope (P b) < slope (P a)) :
      intercept (P a) < intercept (P b) := by
    have g := (G.p_pos.trans (f.outer a)).trans (f.bracket k).1
    rw [crossing,lt_div_iff₀ (sub_pos.mpr k),zero_mul] at g
    exact sub_pos.mp g
  refine ⟨fun e => ?_,dir _ _⟩
  rcases lt_trichotomy (slope (P j)) (slope (P i)) with h|h|h
  · exact h
  · have z : f.x i = f.x j :=
      le_antisymm (le_of_not_gt (fun a => h.not_gt (f.order.mpr a)))
        (le_of_not_gt (fun a => h.not_lt (f.order.mpr a)))
    rw [f.intercept_eq,f.intercept_eq,z] at e
    exact (lt_irrefl _ e).elim
  · exact (not_lt.mpr e.le (dir _ _ h)).elim

theorem optical_eq (i : E) :
    optical (P i) (f.signal i) = f.x i * G.A G.p - G.F (f.x i) := by
  have a : 0 < intercept (P i) := by rw [f.intercept_eq]; exact G.intercept_pos (f.outer i)
  rw [optical,signal,angular,div_div_eq_mul_div,mul_div_cancel_left₀ _ a.ne',
    f.intercept_eq,f.slope_eq,Exterior.Q]
  ring

theorem two (h : intercept (P i) < intercept (P j)) :
    optical (P i) (f.signal i) < optical (P j) (f.signal j) := by
  have b := f.ordered_intercepts.mp h
  have a := f.order.mp b
  have c := (G.strict_support (f.inside _) a).1
  have e := f.above i
  rw [f.slope_eq] at e
  rw [f.optical_eq,f.optical_eq]
  rw [Exterior.line,Exterior.Q] at c
  linarith only [c,mul_pos (sub_pos.mpr a) (sub_pos.mpr e)]

private theorem algebra {a b x y : ℝ} (w : 0 < a) (h : a < b)
    (r : 0 < x) (s : 0 < y) (e : a/x-a < b/y-b) :
    y < b*x/(a+(b-a)*x) := by
  have n := sub_pos.mpr h
  rw [lt_div_iff₀ (show 0 < a+(b-a)*x by positivity)]
  field_simp at e
  linarith only [e]

theorem bound (h : intercept (P i) < intercept (P j)) :
    f.signal j < limit (P i) (P j) (f.signal i) := by
  have a : 0 < intercept (P i) := by rw [f.intercept_eq]; exact G.intercept_pos (f.outer i)
  exact algebra a h (f.positive i) (f.positive j) (f.two h)

theorem half_bound (a : intercept (P i) = 1/2) (b : intercept (P j) = 3/4)
    (u : f.signal i = 3/7) : f.signal j < 9/17 := by
  have e := f.bound (i := i) (j := j) (by rw [a,b]; norm_num)
  rw [limit,a,b,u] at e
  norm_num at e ⊢
  exact e

end Fits
end
end Theory.EventGeometry.Spherical
