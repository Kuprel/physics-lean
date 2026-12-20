import math.EventInnerMass

/-!
# A twice differentiable shell profile

A second finite difference of truncated cubics is linear below
5/2, zero above 11/4, and convex in between. Its second derivative
is the triangular function supported on the shell.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set

def cut (b r : ℝ) := max (b-r) 0
def shape (r : ℝ) := cut (11/4) r^3 - 2*cut (21/8) r^3 + cut (5/2) r^3
def first (r : ℝ) := -3*(cut (11/4) r^2 - 2*cut (21/8) r^2 + cut (5/2) r^2)
def second (r : ℝ) := 6*(cut (11/4) r - 2*cut (21/8) r + cut (5/2) r)

theorem cut_pow (b r : ℝ) (n : ℕ) (k : 1 < n) :
    HasDerivAt (fun x => cut b x^n) (-(n:ℝ)*cut b r^(n-1)) r := by
  have e : cut b = fun y => Layer.depth (y+(9-b)) := by
    funext y
    unfold cut Layer.depth
    rw [show 9-(y+(9-b)) = b-y by ring]
  rw [e]
  simpa using! (Layer.depth_pow (r+(9-b)) n k).comp
    (h:=fun y => y+(9-b)) r ((hasDerivAt_id' r).add_const (9-b))

theorem deriv_shape (r : ℝ) : HasDerivAt shape (first r) r := by
  have k (a : ℝ) := cut_pow a r 3 (by decide)
  apply (((k (11/4)).sub ((k (21/8)).const_mul 2)).add (k (5/2))).congr_deriv
  norm_num [first]
  ring

theorem deriv_first (r : ℝ) : HasDerivAt first (second r) r := by
  have k (a : ℝ) := cut_pow a r 2 (by decide)
  apply ((((k (11/4)).sub ((k (21/8)).const_mul 2)).add (k (5/2))).const_mul
    (-3)).congr_deriv
  norm_num [second]
  ring

theorem below {r : ℝ} (h : r ≤ 5/2) :
    shape r = 3/32*(21/8-r) ∧ first r = -(3/32) ∧ second r = 0 := by
  simp only [shape,first,second,cut,max_eq_left (show 0 ≤ 11/4-r by linarith),
    max_eq_left (show 0 ≤ 21/8-r by linarith),max_eq_left (sub_nonneg.mpr h)]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem above {r : ℝ} (h : 11/4 ≤ r) :
    shape r = 0 ∧ first r = 0 ∧ second r = 0 := by
  simp [shape,first,second,cut,max_eq_right (show 11/4-r ≤ 0 by linarith),
    max_eq_right (show 21/8-r ≤ 0 by linarith),max_eq_right (show 5/2-r ≤ 0 by linarith)]

theorem second_range (r : ℝ) : 0 ≤ second r ∧ second r ≤ 3/4 := by
  rcases le_total r (5/2) with a|a
  · rw [(below a).2.2]; norm_num
  rcases le_total (11/4) r with b|b
  · rw [(above b).2.2]; norm_num
  rw [second,cut,cut,cut,max_eq_left (sub_nonneg.mpr b),max_eq_right (sub_nonpos.mpr a)]
  cases le_total (21/8) r with
  | inl p => rw [max_eq_right (sub_nonpos.mpr p)]; constructor <;> linarith
  | inr p => rw [max_eq_left (sub_nonneg.mpr p)]; constructor <;> linarith

theorem first_range (r : ℝ) : -(3/32) ≤ first r ∧ first r ≤ 0 := by
  have m := monotone_of_hasDerivAt_nonneg deriv_first (fun x => (second_range x).1)
  constructor
  · rcases le_total r (5/2) with a|a
    · exact (below a).2.1.ge
    · exact (below (r:=5/2) le_rfl).2.1.symm.le.trans (m a)
  · rcases le_total (11/4) r with b|b
    · exact (above b).2.1.le
    · exact (m b).trans (above le_rfl).2.1.le

theorem decreasing : Antitone shape :=
  antitone_of_hasDerivAt_nonpos deriv_shape (fun x => (first_range x).2)

theorem nonnegative (r : ℝ) : 0 ≤ shape r := by
  rcases le_total (11/4) r with b|b
  · exact (above b).1.ge
  · exact (above le_rfl).1.ge.trans (decreasing b)

end
end Theory.EventGeometry.Spherical.Radial.Shell
