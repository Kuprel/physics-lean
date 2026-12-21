import math.EnergyWeight

/-!
# Combining two independent Gaussian weights in three dimensions

The separation of the two observations gets half the exponent.
The remaining Gaussian integral is a strictly positive factor.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real
abbrev Stage := EuclideanSpace ℝ (Fin 3)

def gauss (a : ℝ) (x : Stage) := exp (-a*‖x‖^2)

variable {a : ℝ} {F : Stage → ℝ} {M : ℝ}

theorem gaussian_pos (p : 0 < a) : 0 < ∫ x, gauss a x := by
  unfold gauss
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm p]
  positivity

theorem gaussian_finite (p : 0 < a) : Integrable (gauss a) :=
  Integrable.of_integral_ne_zero (gaussian_pos p).ne'

theorem gaussian_product (p : 0 < a) (c : Measurable F) (b : ∀ x, |F x| ≤ M) :
    Integrable (fun x => gauss a x * F x) := by
  refine ((gaussian_finite p).mul_const M).mono'
    ((show Measurable (gauss a) by unfold gauss; fun_prop).mul c).aestronglyMeasurable ?_
  filter_upwards with x
  have q : 0 ≤ gauss a x := (exp_pos _).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg q]
  exact mul_le_mul_of_nonneg_left (b x) q

theorem split_gauss (a : ℝ) (x y : Stage) :
    gauss (2*a) x * gauss (2*a) (y+x) =
      gauss (4*a) (x+(1/2:ℝ) • y) * gauss a y := by
  unfold gauss
  rw [← exp_add,← exp_add,add_comm y x,norm_add_sq_real,norm_add_sq_real,
    norm_smul,real_inner_smul_right,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  congr 1
  ring

theorem change_variables (a : ℝ) (x : Stage) (F : Stage → ℝ) :
    gauss (2*a) x * (∫ y, gauss (2*a) y * F (y-x)) =
      ∫ y, gauss (4*a) (x+(1/2:ℝ) • y) * (gauss a y * F y) := by
  rw [← integral_add_right_eq_self _ x,← integral_const_mul]
  simp only [add_sub_cancel_right,← mul_assoc,split_gauss]

theorem gaussian_shift (p : 0 < a) (v : Stage) :
    Integrable (fun x => gauss a (x+v)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_add_right_eq_self]
  exact (gaussian_pos p).ne'

end
end Theory.RadialEnergy
