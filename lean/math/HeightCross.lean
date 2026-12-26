import math.HeightMoment

/-!
# The product of the two discarded vectors vanishes at first order
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]

theorem residual (p q : relative N) (a b : ℕ) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 * ⟪mode N b true y (particleVector N p) -
        particleVector N (insert b p),mode N a false y (particleVector N q) -
        particleVector N (erase a q)⟫_ℂ) atTop (𝓝 0) := by
  have h := (((loss_zero a).mul_const (allowance (a+2) q)).const_mul
    (((b:ℝ)+2) * allowance (b+2) p))
  rw [zero_mul,mul_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  have s := estimate p b true hy
  have t := estimate q a false hy
  simp only [Droplet.Multipole.move,Bool.false_eq_true,ite_false,ite_true] at s t
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul s t (norm_nonneg _) (le_trans (norm_nonneg _) s))) (sq_nonneg _)) ?_
  unfold loss
  exact le_of_eq (by field_simp)

theorem split_pair (p q : relative N) (a b : ℕ) (y : ℝ) :
    let P := particleVector N p
    let Q := particleVector N q
    let B := particleVector N (insert b p)
    let A := particleVector N (erase a q)
    let X := mode N b true y P
    let Y := mode N a false y Q
    ⟪P,mode N b false y Y⟫_ℂ - ⟪P,particleVector N (erase b (erase a q))⟫_ℂ =
      (⟪B,Y⟫_ℂ - ⟪B,A⟫_ℂ) +
      (⟪P,mode N b false y A⟫_ℂ - ⟪P,particleVector N (erase b (erase a q))⟫_ℂ) +
      ⟪X-B,Y-A⟫_ℂ := by
  dsimp only
  rw [← show (mode N b true y).adjoint = mode N b false y from switch N b true y,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    inner_sub_left,inner_sub_right,inner_sub_right]
  abel

end
end Theory.Giant.Sea.Height
