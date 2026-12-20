import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Derivatives of the droplet kernel

The formulas are in relative coordinates a, b on the plane and height y.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false

def den (a b y : ℝ) := a^2+b^2+y^2
def base (a b y : ℝ) := y^2 / den a b y ^ 2
def side (a b y : ℝ) := -4*y^2*a / den a b y ^ 3
def side2 (a b y : ℝ) := -4*y^2 / den a b y ^ 3 + 24*y^2*a^2 / den a b y ^ 4
def height (a b y : ℝ) := 2*y / den a b y ^ 2 - 4*y^3 / den a b y ^ 3
def height2 (a b y : ℝ) :=
  2 / den a b y ^ 2 - 20*y^2 / den a b y ^ 3 + 24*y^4 / den a b y ^ 4

theorem den_pos (a b : ℝ) {y : ℝ} (hy : 0 < y) : 0 < den a b y := by unfold den; positivity

theorem den_flip (a b y : ℝ) : den a b y = den b a y := by rw [den, den, add_comm (a^2)]

theorem base_flip (a b y : ℝ) : base a b y = base b a y := by rw [base, base, den_flip]

variable (a b : ℝ) {y : ℝ} (hy : 0 < y)
include hy

theorem side_rate : HasDerivAt (fun s => base s b y) (side a b y) a := by
  have h : HasDerivAt (fun s => den s b y) (2*a) a := by
    simpa [den] using (((hasDerivAt_id' a).pow 2).add_const (b^2)).add_const (y^2)
  have hp := den_pos a b hy
  apply ((hasDerivAt_const a (y^2)).div (h.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [Pi.pow_apply, side]
  field_simp
  ring

theorem side2_rate : HasDerivAt (fun s => side s b y) (side2 a b y) a := by
  have h : HasDerivAt (fun s => den s b y) (2*a) a := by
    simpa [den] using (((hasDerivAt_id' a).pow 2).add_const (b^2)).add_const (y^2)
  have hp := den_pos a b hy
  apply (((hasDerivAt_id' a).const_mul (-4*y^2)).div (h.pow 3)
    (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [Pi.pow_apply, side2]
  field_simp
  ring

theorem height_rate : HasDerivAt (base a b) (height a b y) y := by
  have h : HasDerivAt (fun s => den a b s) (2*y) y := by
    simpa [den] using ((hasDerivAt_id' y).pow 2).const_add (a^2+b^2)
  have hp := den_pos a b hy
  apply (((hasDerivAt_id' y).pow 2).div (h.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv
  simp only [Pi.pow_apply, height]
  field_simp
  ring

theorem height2_rate : HasDerivAt (height a b) (height2 a b y) y := by
  have h : HasDerivAt (fun s => den a b s) (2*y) y := by
    simpa [den] using ((hasDerivAt_id' y).pow 2).const_add (a^2+b^2)
  have hp := den_pos a b hy
  apply ((((hasDerivAt_id' y).const_mul 2).div (h.pow 2) (pow_ne_zero _ hp.ne')).sub
    ((((hasDerivAt_id' y).pow 3).const_mul 4).div (h.pow 3)
      (pow_ne_zero _ hp.ne'))).congr_deriv
  simp only [Pi.pow_apply, height2]
  field_simp
  ring

theorem kernel_equation :
    side2 a b y + side2 b a y + height2 a b y - y⁻¹ * height a b y = 0 := by
  unfold side2 height2 height
  rw [den_flip b]
  have h := den_pos a b hy
  field_simp
  unfold den
  ring

end
end Theory.Droplet
