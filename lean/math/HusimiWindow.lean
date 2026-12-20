import math.HusimiCommutator
import math.DropletWindow

/-!
# Radial cutoffs for a scalar measurement at positive height

Separate the angular degree from the radial exponent. This family
is stable under the derivatives needed for center subtraction.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false

def shade (r : ℕ) (y : ℝ) (z : ℂ) := (y^2 / (‖z‖^2 + y^2))^r

def filterMode (l r : ℕ) (y : ℝ) (z : ℂ) := (shade r y z:ℂ) * z^l

theorem filter_window (q : ℕ) (y : ℝ) :
    filterMode q (q+2) y = Droplet.Multipole.window q y := rfl

variable {l r : ℕ} {y : ℝ}

theorem shade_cont (r : ℕ) (hy : 0 < y) : Continuous (shade r y) := by
  unfold shade
  fun_prop (disch := intros; positivity)

theorem shade_bounds (r : ℕ) (hy : 0 < y) (z : ℂ) :
    0 ≤ shade r y z ∧ shade r y z ≤ 1 := by
  unfold shade
  exact ⟨by positivity,pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _)))⟩

theorem filter_bound (h : l ≤ r) (hy : 0 < y) (z : ℂ) :
    ‖filterMode l r y z‖ ≤ y^l := by
  have a : y^2 / (‖z‖^2 + y^2) * ‖z‖ ≤ y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),sq y,mul_assoc y y]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖-y)]) hy.le
  rw [filterMode,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (shade_bounds r hy z).1,norm_pow,shade]
  calc
    _ ≤ (y^2 / (‖z‖^2 + y^2))^l * ‖z‖^l :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))) h)
        (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) a _

theorem filter_test (h : l ≤ r) (hy : 0 < y) : Test (filterMode l r y) :=
  ⟨(Complex.continuous_ofReal.comp (shade_cont r hy)).mul (continuous_id.pow _),
   _,filter_bound h hy⟩

end
end Theory.Husimi
