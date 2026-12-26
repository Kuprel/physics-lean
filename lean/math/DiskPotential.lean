import math.DiskChart
import math.DiskMobius
import math.BulkLimit

/-!
# Exact potential of the black disk

Use a disk automorphism to make the kernel radial. The Jacobian
cancels the conformal denominator. This computes the disk integral
in Lin–Lunin–Maldacena (2.22) for every planar point and y > 0.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Metric
open Real (pi)
open scoped ComplexConjugate

variable {x a w : ℂ} {y A B : ℝ}

theorem move_center (h : x = ((1+B:ℝ) : ℂ) * a) (q : (1+B)*‖a‖^2 = 1-A)
    (hd : denom a w ≠ 0) :
    move a w - x = (A*w - B*a) / denom a w := by
  have k : (((1+B:ℝ) : ℂ) * a) * conj a = 1 - (A:ℂ) := by
    rw [mul_assoc, mul_comm a (conj a), ← normSq_eq_conj_mul_self, normSq_eq_norm_sq,
      ← Complex.ofReal_mul, q, Complex.ofReal_sub, Complex.ofReal_one]
  rw [move, div_sub' hd, div_left_inj₀ hd, h, denom]
  push_cast at *
  linear_combination -w * k

theorem square_center (a w : ℂ) (A B : ℝ) :
    ‖(A:ℂ)*w - B*a‖^2 + (A*B)*‖denom a w‖^2 =
      (A + B*‖a‖^2)*(A*‖w‖^2+B) := by
  simp only [← normSq_eq_norm_sq, denom, normSq_sub, normSq_add, normSq_mul,
    normSq_conj, normSq_ofReal, normSq_one, one_mul, conj_re, mul_re, conj_im, mul_im,
    ofReal_re, ofReal_im]
  ring

theorem denominator_identity (p : Chart x y A B)
    (h : x = ((1+B:ℝ) : ℂ) * a) (q : (1+B)*‖a‖^2 = 1-A) (hd : denom a w ≠ 0) :
    ‖move a w - x‖^2 + y^2 =
      (1-‖a‖^2) * (A*‖w‖^2+B) / ‖denom a w‖^2 := by
  rw [move_center h q hd, norm_div, div_pow, p.height, div_add' _ _ _
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hd)), square_center]
  rw [show A + B*‖a‖^2 = 1-‖a‖^2 by linarith]

theorem jac_kernel (p : Chart x y A B)
    (h : x = ((1+B:ℝ) : ℂ) * a) (q : (1+B)*‖a‖^2 = 1-A)
    (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    jac a w * kernel x y (move a w) = A*B / (A*‖w‖^2+B)^2 := by
  have hd := denom_ne ha hw
  rw [kernel, denominator_identity p h q hd, jac, p.height]
  have h0 := gap_pos ha
  have h1 := norm_pos_iff.mpr hd
  field_simp

theorem radial_integral (hA : 0 < A) (hB : 0 < B) :
    (∫ w : ℂ in ball 0 1, A*B / (A*‖w‖^2+B)^2) = pi * (A/(A+B)) := by
  let f : ℝ → ℝ := fun u => A*B / (A*max u 0 + B)^2
  let g : ℝ → ℝ := fun u => A*u/(A*u+B)
  have hf : Continuous f := by unfold f; fun_prop (disch := intros; positivity)
  have hg (u : ℝ) (hu : 0 ≤ u) : HasDerivAt g (f u) u := by
    have k := (hasDerivAt_id' u).const_mul A
    apply (k.div (k.add_const B) (by dsimp; positivity)).congr_deriv
    rw [show f u = A*B / (A*u+B)^2 by simp only [f, max_eq_left hu]]
    ring
  simpa only [f, g, max_eq_left (sq_nonneg _), one_pow, mul_one, mul_zero, zero_div, sub_zero]
    using disk_integral hf hg (zero_le_one : (0:ℝ) ≤ 1)

theorem black_integral (x : ℂ) (y : ℝ) :
    extend black x y = pi⁻¹ * ∫ z in ball 0 1, kernel x y z := by
  have e (z : ℂ) : kernel x y z • black z = (ball 0 1).indicator (kernel x y) z := by
    by_cases h : z ∈ ball (0:ℂ) 1 <;> simp [black, h]
  simp_rw [extend, e, integral_indicator measurableSet_ball, smul_eq_mul]

theorem Chart.potential (p : Chart x y A B) : extend black x y = A/(A+B) := by
  obtain ⟨a,ha,h,q⟩ := p.center
  rw [black_integral, move_integral ha, ← inv_mul_cancel_left₀ Real.pi_ne_zero (A/(A+B)),
    ← radial_integral p.posA p.posB]
  apply congrArg (pi⁻¹ * ·)
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  exact jac_kernel p h q ha (by simpa using hw)

theorem disk_exact (x : ℂ) (hy : 0 < y) :
    extend black x y = 1/2 - delta x y / (2 * gap x y) := by
  have p := chart x hy
  rw [p.potential, p.gap_eq]
  have h := add_pos p.posA p.posB
  have d := p.delta_eq
  field_simp
  linarith

end
end Theory.Droplet
