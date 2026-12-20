import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# A restriction on every positive measure for one complex coordinate

For any measure supporting the relevant monomial states, weighting
by another factor of the squared radius increases the expectation
of any nonnegative integral power of the squared radius. The measure
need not be rotationally symmetric or have a density.
-/
namespace Theory.Droplet.SingleCoordinate
noncomputable section
set_option autoImplicit false
open MeasureTheory

def radial (m : ℕ) (z : ℂ) := (‖z‖^2)^m

def mass (μ : Measure ℂ) (m : ℕ) := ∫ z, radial m z ∂μ

structure State (μ : Measure ℂ) (m : ℕ) : Prop where
  finite : Integrable (radial m) μ
  positive : 0 < mass μ m

variable {μ : Measure ℂ} {m q : ℕ}

theorem radial_order (m q : ℕ) {a : ℝ} (p : 0 ≤ a) (z : ℂ) :
    0 ≤ radial (m+q+1) z - a * radial (m+q) z -
      a^q * (radial (m+1) z - a * radial m z) := by
  have d : 0 ≤ ((‖z‖^2)^q - a^q) * (‖z‖^2 - a) := by
    rcases le_total a (‖z‖^2) with b|b
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p b q)) (sub_nonneg.mpr b)
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) b q)) (sub_nonpos.mpr b)
  apply (mul_nonneg (pow_nonneg (sq_nonneg ‖z‖) m) d).trans_eq
  simp only [radial,pow_add]
  ring

theorem ordered (u : State μ m) (v : State μ (m+1)) (w : State μ (m+q))
    (x : State μ (m+q+1)) :
    mass μ (m+q) / mass μ m ≤ mass μ (m+q+1) / mass μ (m+1) := by
  let a := mass μ (m+1) / mass μ m
  have p : 0 < a := div_pos v.positive u.positive
  have b : 0 ≤ ∫ z, radial (m+q+1) z - a * radial (m+q) z -
      a^q * (radial (m+1) z - a * radial m z) ∂μ :=
    integral_nonneg fun z => radial_order m q p.le z
  have l : Integrable (fun z => radial (m+q+1) z - a * radial (m+q) z) μ :=
    x.finite.sub (w.finite.const_mul a)
  have r : Integrable (fun z => radial (m+1) z - a * radial m z) μ :=
    v.finite.sub (u.finite.const_mul a)
  rw [integral_sub l (r.const_mul (a^q)),
    integral_sub x.finite (w.finite.const_mul a),integral_const_mul,integral_const_mul,
    integral_sub v.finite (u.finite.const_mul a),integral_const_mul] at b
  change 0 ≤ mass μ (m+q+1) - a * mass μ (m+q) -
    a^q * (mass μ (m+1) - a * mass μ m) at b
  rw [show a * mass μ m = mass μ (m+1) from div_mul_cancel₀ _ u.positive.ne',
    sub_self,mul_zero,sub_zero,sub_nonneg] at b
  rw [div_le_div_iff₀ u.positive v.positive,mul_comm (mass μ (m+q))]
  rwa [show a = mass μ (m+1) / mass μ m from rfl,div_mul_eq_mul_div,
    div_le_iff₀ u.positive] at b

end
end Theory.Droplet.SingleCoordinate
