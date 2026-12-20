import math.DropletKernel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Complexifying the droplet kernel along lines

A disk around a positive-height point works simultaneously for every
plane integration variable. Bound the linear coefficient by evaluating
the real quadratic at ±1, then control the complex perturbation by half
the original denominator.
-/
namespace Theory.Droplet.Pencil
noncomputable section
set_option autoImplicit false
open Metric Set
open scoped InnerProductSpace

def sqDist (x : ℂ) (y : ℝ) (z : ℂ) := ‖x-z‖^2 + y^2

def speed (v : ℂ) (h : ℝ) := ‖v‖^2 + h^2

def linear (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (z : ℂ) :=
  2 * (⟪x-z,v⟫_ℝ + y*h)

theorem expansion (x : ℂ) (y : ℝ) (v : ℂ) (h t : ℝ) (z : ℂ) :
    sqDist (x+t • v) (y+t*h) z =
      sqDist x y z + (linear x y v h z * t + speed v h * t^2) := by
  rw [sqDist, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, sqDist, linear, speed]
  ring

theorem linear_bound (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (z : ℂ) :
    |linear x y v h z| ≤ sqDist x y z + speed v h := by
  have a (t : ℝ) : 0 ≤ sqDist x y z + (linear x y v h z*t + speed v h*t^2) := by
    rw [← expansion, sqDist]
    positivity
  rw [abs_le]
  constructor <;> linarith [a 1,a (-1)]

def window (y : ℝ) (v : ℂ) (h : ℝ) :=
  {w : ℂ | ‖w‖ < 1 ∧ ‖w‖ * (y^2 + 2*speed v h) < y^2/2}

theorem window_open (y : ℝ) (v : ℂ) (h : ℝ) : IsOpen (window y v h) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_norm.mul continuous_const) continuous_const)

theorem center {y : ℝ} (hy : 0 < y) (v : ℂ) (h : ℝ) : 0 ∈ window y v h := by
  simp only [window, mem_ofPred, norm_zero, zero_mul]
  exact ⟨zero_lt_one, by positivity⟩

def den (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (z w : ℂ) : ℂ :=
  ↑(sqDist x y z) + (↑(linear x y v h z) * w + ↑(speed v h) * w^2)

theorem perturb {a b c d r : ℝ} (hd : d ≤ a) (hc : 0 ≤ c) (hb : |b| ≤ a+c)
    (hr : 0 ≤ r) (hw : r < 1) (hp : r * (d + 2*c) < d/2) (hd0 : 0 < d) :
    |b| * r + c*r^2 < a/2 := by
  have t : r < 1/2 := by
    apply lt_of_mul_lt_mul_right _ hd0.le
    nlinarith [mul_nonneg hr hc]
  calc
    _ ≤ (a+c)*r + c*r := by
      exact add_le_add (mul_le_mul_of_nonneg_right hb hr)
        (mul_le_mul_of_nonneg_left (by nlinarith) hc)
    _ < a/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr t.le)]

variable {y : ℝ} {v : ℂ} {h : ℝ} {w : ℂ}

theorem lower (hy : 0 < y) (hw : w ∈ window y v h) (x z : ℂ) :
    sqDist x y z/2 < ‖den x y v h z w‖ := by
  have ha : y^2 ≤ sqDist x y z := le_add_of_nonneg_left (sq_nonneg _)
  have hc : 0 ≤ speed v h := by unfold speed; positivity
  have a := perturb ha hc (linear_bound x y v h z) (norm_nonneg w) hw.1 hw.2
    (sq_pos_of_pos hy)
  have b := norm_add_le (↑(linear x y v h z) * w) (↑(speed v h) * w^2)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc] at b
  apply lt_of_lt_of_le _ (norm_sub_le_norm_add _ _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans ha)]
  linarith

theorem nonzero (hy : 0 < y) (hw : w ∈ window y v h) (x z : ℂ) :
    den x y v h z w ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by unfold sqDist; positivity) (lower hy hw x z))


def rational (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (z w : ℂ) :=
  (↑y + w * ↑h)^2 / den x y v h z w ^ 2

theorem real_axis (x : ℂ) (y : ℝ) (v : ℂ) (h : ℝ) (z : ℂ) (t : ℝ) :
    rational x y v h z t = ↑(kernel (x + t • v) (y+t*h) z) := by
  have h0 : kernel (x+t • v) (y+t*h) z = (y+t*h)^2 / sqDist (x+t • v) (y+t*h) z ^ 2 := by
    rw [kernel, norm_sub_rev, sqDist]
  rw [h0, expansion, rational, den]
  push_cast
  rfl

theorem bound (hy : 0 < y) (hw : w ∈ window y v h) (x z : ℂ) :
    ‖rational x y v h z w‖ ≤ (4 * (y + |h|)^2 / y^2) * kernel x y z := by
  have ha : 0 < sqDist x y z := by unfold sqDist; positivity
  have hn : ‖↑y + w * ↑h‖ ≤ y + |h| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hw.1.le)
  rw [rational, norm_div, norm_pow, norm_pow]
  calc
    _ ≤ (y+|h|)^2 / (sqDist x y z / 2)^2 :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (lower hy hw x z).le _)
    _ = _ := by
      rw [kernel, norm_sub_rev, ← show sqDist x y z = ‖x-z‖^2 + y^2 from rfl]
      field_simp
      norm_num

end
end Theory.Droplet.Pencil
