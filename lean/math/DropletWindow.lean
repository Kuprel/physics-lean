import math.DropletFarMoment
import math.LLMInterior

/-!
# An integrable cutoff from the measurement height

The window at order k has finite mass against every bounded operator
field. Its deviation from a monomial costs two additional powers of the
radius, with a coefficient decreasing as the inverse height squared.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate

def window (k : ℕ) (y : ℝ) (z : ℂ) := (damping k y z:ℂ) * z^k

def loss (k : ℕ) (y : ℝ) := ((k:ℝ)+2)/y^2

theorem loss_nonneg (k : ℕ) (y : ℝ) : 0 ≤ loss k y := by unfold loss; positivity

theorem loss_zero (k : ℕ) : Tendsto (loss k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))

variable {y : ℝ}

theorem deviation (k : ℕ) (hy : 0 < y) (z : ℂ) :
    1 - damping k y z ≤ loss k y * ‖z‖^2 := by
  let b := y^2 / (‖z‖^2+y^2)
  have u : 0 ≤ b := by unfold b; positivity
  have a := one_add_mul_le_pow (by linarith : -2 ≤ b-1) (k+2)
  rw [add_sub_cancel, Nat.cast_add, Nat.cast_ofNat] at a
  have e : 1-b ≤ ‖z‖^2 / y^2 := calc
    _ = ‖z‖^2 / (‖z‖^2+y^2) := by unfold b; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
  change 1-b^(k+2) ≤ _
  rw [loss,div_mul_eq_mul_div, mul_div_assoc]
  exact le_trans (by linarith : 1-b^(k+2) ≤ ((k:ℝ)+2)*(1-b))
    (mul_le_mul_of_nonneg_left e (by positivity))

theorem window_error (k : ℕ) (hy : 0 < y) (z : ℂ) :
    ‖window k y z - z^k‖ ≤ loss k y * ‖z‖^(k+2) := by
  rw [window,← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (damping_bounds k hy z).2),
    neg_sub,norm_pow,pow_add,mul_comm (‖z‖^k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (deviation k hy z) (by positivity)

theorem window_continuous (k : ℕ) (hy : 0 < y) : Continuous (window k y) := by
  unfold window damping
  fun_prop (disch := intros; positivity)

def size (k : ℕ) (y : ℝ) := y^2 * (y/2)^k

theorem window_bound (k : ℕ) (hy : 0 < y) (z : ℂ) :
    ‖window k y z‖ ≤ size k y * kernel 0 y z := by
  have h : y^2 / (‖z‖^2 + y^2) * ‖z‖ ≤ y/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hy.le (sq_nonneg (‖z‖-y))]
  rw [window,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (damping_bounds k hy z).1,norm_pow,damping,pow_add,mul_right_comm,← mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h k)
    (by positivity))
  rw [size,kernel,sub_zero,div_pow]
  generalize ‖z‖^2 + y^2 = s
  exact le_of_eq (by ring)

theorem window_integrable (k : ℕ) (hy : 0 < y) : Integrable (window k y) :=
  ((kernel_integrable 0 hy).const_mul (size k y)).mono'
    (window_continuous k hy).aestronglyMeasurable (ae_of_all _ (window_bound k hy))

end
end Theory.Droplet.Multipole
