import math.CornerQuadratic

/-!
# Second-order control with only pointwise differentiability of the gradient

A Fréchet derivative of the gradient at the origin gives a uniform
quadratic remainder on rays. The Hessian need not be supplied at
other points, and its symmetry is not an extra assumption.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric

variable {f : ℂ → ℝ} {H : Hessian} {ε : ℝ}

structure Second (f : ℂ → ℝ) (H : Hessian) : Prop where
  first : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ f z
  second : HasFDerivAt (fderiv ℝ f) H 0

theorem Second.taylor (d : Second f H) (b : 0 < ε) :
    ∀ᶠ z in 𝓝 (0:ℂ), |f z - f 0 - fderiv ℝ f 0 z - quadratic H z| ≤ ε*‖z‖^2 := by
  obtain ⟨r,h,u⟩ := Metric.mem_nhds_iff.mp (d.first.and (d.second.isLittleO.bound b))
  filter_upwards [ball_mem_nhds _ h] with z a
  let L := fderiv ℝ f 0
  let v := fun t : ℝ => f (t • z) - f 0 - t*L z - t^2*quadratic H z
  let w := fun t : ℝ => (fderiv ℝ f (t • z) - L - H (t • z)) z
  have sub (t : ℝ) (e : t ∈ Icc (0:ℝ) 1) : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg e.1]
    exact mul_le_of_le_one_left (norm_nonneg _) e.2
  have near (t : ℝ) (e : t ∈ Icc (0:ℝ) 1) : t • z ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right] at a ⊢
    exact (sub t e).trans_lt a
  have p (t : ℝ) (e : t ∈ Icc (0:ℝ) 1) : HasDerivAt v (w t) t := by
    have g := ((u (near t e)).1.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id' t).smul_const z)
    apply (((g.sub_const (f 0)).sub ((hasDerivAt_id' t).mul_const (L z))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (quadratic H z))).congr_deriv
    simp only [w,quadratic,one_smul,sub_apply,map_smul,
      smul_apply,smul_eq_mul]
    norm_num
    ring
  have q (t : ℝ) (e : t ∈ Icc (0:ℝ) 1) : ‖w t‖ ≤ ε*‖z‖^2 := by
    have i := (u (near t e)).2
    simp only [sub_zero] at i
    rw [sq,← mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (i.trans (mul_le_mul_of_nonneg_left (sub t e) b.le))
        (norm_nonneg _))
  have s := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t e => (p t e).hasDerivWithinAt) q (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa [v,L,Real.norm_eq_abs] using s

end
end Theory.SelfDualCorner
