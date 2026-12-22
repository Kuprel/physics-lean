import math.CornerOrbit

/-!
# The region left between the corner and weak coupling

A uniform lower bound on the height turns the chamber into a closed
set. Rational grids can be chosen to approach it from above and from
the right. This preserves the curved boundary condition.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology Metric

variable {τ : ℂ}

theorem height (p : chamber τ) : 1/2 ≤ τ.im := by
  have h := Complex.norm_le_abs_re_add_abs_im τ
  rw [abs_of_nonneg p.2.1,abs_of_pos p.1] at h
  linarith only [h,p.2.2.1,p.2.2.2]

theorem closed_chamber : IsClosed {τ : ℂ | chamber τ} := by
  have e : {τ : ℂ | chamber τ} =
      {τ : ℂ | 1/2 ≤ τ.im} ∩ ({τ : ℂ | 0 ≤ τ.re} ∩
        ({τ : ℂ | τ.re ≤ 1/2} ∩ {τ : ℂ | 1 ≤ ‖τ‖})) := by
    ext τ
    change chamber τ ↔ 1/2 ≤ τ.im ∧ 0 ≤ τ.re ∧ τ.re ≤ 1/2 ∧ 1 ≤ ‖τ‖
    exact ⟨fun h => ⟨height h,h.2⟩,fun h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2⟩⟩
  rw [e]
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const continuous_norm)))

theorem northeast (p : chamber τ) {z : ℂ} (a : τ.re ≤ z.re)
    (b : τ.im ≤ z.im) (c : z.re ≤ 1/2) : chamber z := by
  refine ⟨p.1.trans_le b,p.2.1.trans a,c,p.2.2.2.trans ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  exact add_le_add (mul_self_le_mul_self p.2.1 a) (mul_self_le_mul_self p.1.le b)

end
end Theory.SelfDualCorner
