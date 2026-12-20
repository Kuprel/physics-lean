import math.FluxDisk
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dipole and angular momentum of a displaced disk
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric
open Real (pi)

def dipole (f : ℂ → ℝ) := ∫ z, f z • z
def inertia (f : ℂ → ℝ) := ∫ z, f z • (‖z‖^2)

theorem disk_dipole (c : ℂ) {R : ℝ} (h : 0 < R) :
    dipole (disk c R) = (pi * R^2) • c := by
  have a : IntegrableOn (fun w : ℂ => R • w) (ball 0 1) :=
    integrable_ball (by fun_prop) _ _
  rw [dipole,disk_change (fun z => z) c h,
    integral_add a (integrable_ball (continuous_const (y := c)) _ _),
    integral_smul,center_zero,smul_zero,zero_add,full,smul_smul,mul_comm]

theorem square_average (c : ℂ) (R : ℝ) :
    (∫ z : ℂ in ball 0 1, ‖R • z + c‖^2) = pi * (R^2/2 + ‖c‖^2) := by
  have p (z : ℂ) : ‖R • z + c‖^2 =
      R^2 * ‖z‖^2 + 2 * inner ℝ c (R • z) + ‖c‖^2 := by
    rw [norm_add_sq_real,real_inner_comm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have a : IntegrableOn (fun z : ℂ => R^2 * ‖z‖^2) (ball 0 1) :=
    integrable_ball (by fun_prop) _ _
  have b : IntegrableOn (fun z : ℂ => 2 * inner ℝ c (R • z)) (ball 0 1) :=
    integrable_ball (by fun_prop) _ _
  have v : IntegrableOn (fun z : ℂ => R^2 * ‖z‖^2 + 2 * inner ℝ c (R • z)) (ball 0 1) :=
    a.add b
  have t : IntegrableOn (fun z : ℂ => R • z) (ball 0 1) := integrable_ball (by fun_prop) _ _
  simp_rw [p]
  rw [integral_add v (integrable_ball continuous_const _ _),integral_add a b,
    integral_const_mul,integral_const_mul,integral_inner t,integral_smul,center_zero,
    smul_zero,inner_zero_right,full,smul_eq_mul,radial_mass]
  ring

theorem disk_inertia (c : ℂ) {R : ℝ} (h : 0 < R) :
    inertia (disk c R) = pi * R^2 * (R^2/2 + ‖c‖^2) := by
  rw [inertia,disk_change (fun z => ‖z‖^2) c h,square_average,smul_eq_mul]
  ring

theorem dipole_sub (c p : ℂ) (R r : ℝ) :
    dipole (disk c R - disk p r) = dipole (disk c R) - dipole (disk p r) := by
  simp only [dipole,Pi.sub_apply,sub_smul]
  exact integral_sub (integrable_disk (f := fun z => z) continuous_id c R)
    (integrable_disk (f := fun z => z) continuous_id p r)

theorem inertia_sub (c p : ℂ) (R r : ℝ) :
    inertia (disk c R - disk p r) = inertia (disk c R) - inertia (disk p r) := by
  simp only [inertia,Pi.sub_apply,sub_smul]
  exact integral_sub (integrable_disk (f := fun z => ‖z‖^2) (by fun_prop) c R)
    (integrable_disk (f := fun z => ‖z‖^2) (by fun_prop) p r)

end
end Theory.Droplet.Flux
