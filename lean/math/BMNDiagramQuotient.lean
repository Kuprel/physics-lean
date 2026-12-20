import math.BMNDiagramCubic

/-!
# Quotients and the exponential of a third-order term
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real

namespace Cubic
variable {f g : ℝ → ℝ} {a b c d A B C D : ℝ}

theorem polynomial (a b c d : ℝ) :
    Cubic (fun e => a+b*e+c*e^2+d*e^3) a b c d := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [add_sub_cancel_left,mul_div_cancel_right₀ _ (pow_ne_zero _ (show 0 < e from he).ne')]

theorem divide (h : Cubic f a b c d) (k : Cubic g A B C D) (u : A ≠ 0)
    {p q r s : ℝ} (h₀ : a=A*p) (h₁ : b=A*q+B*p) (h₂ : c=A*r+B*q+C*p)
    (h₃ : d=A*s+B*r+C*q+D*p) :
    Cubic (fun e => f e/g e) p q r s := by
  have w := h.minus (k.times (polynomial p q r s))
  rw [← h₀,← h₁,← h₂,← h₃,sub_self,sub_self,sub_self,sub_self] at w
  have z := (Tendsto.div w k.value u).add_const s
  rw [zero_div,zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin,k.value.eventually_ne u] with e he n
  have l : 0 < e := he
  simp only [Pi.div_apply]
  field_simp
  ring

theorem ratio (h : Cubic f 0 0 0 d) :
    Tendsto (fun e => f e/e^3) (𝓝[>] 0) (𝓝 d) := by
  simpa only [Cubic,zero_mul,add_zero,sub_zero] using h

theorem exponential (h : Cubic f 0 0 0 d) : Cubic (fun e => exp (f e)) 1 0 0 d := by
  have p := (h.ratio.mul h.value).abs
  rw [mul_zero,abs_zero] at p
  have q : Tendsto (fun e => (exp (f e)-1-f e)/e^3) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ p
    filter_upwards [h.value.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with e he
    rw [abs_div,div_mul_eq_mul_div,← sq,abs_div,abs_of_nonneg (sq_nonneg (f e))]
    exact div_le_div_of_nonneg_right (abs_exp_sub_one_sub_id_le he.le) (abs_nonneg _)
  have w := q.add h.ratio
  rw [zero_add] at w
  apply w.congr
  intro e
  ring

end Cubic

end
end Theory.PlaneWave.Diagram
