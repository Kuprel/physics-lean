import math.CornerSpectral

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

def band (r Y : ℝ) :=
  {τ : ℂ | chamber τ ∧ r ≤ dist τ corner ∧ τ.im ≤ Y}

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

theorem compact_band (r Y : ℝ) : IsCompact (band r Y) := by
  have closed : IsClosed (band r Y) :=
    closed_chamber.inter ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le Complex.continuous_im continuous_const))
  apply (isCompact_closedBall (0:ℂ) (1/2+Y)).of_isClosed_subset closed
  intro z h
  rw [mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg h.1.2.1,abs_of_pos h.1.1]
  exact add_le_add h.1.2.2.1 h.2.2

theorem northeast (p : chamber τ) {z : ℂ} (a : τ.re ≤ z.re)
    (b : τ.im ≤ z.im) (c : z.re ≤ 1/2) : chamber z := by
  refine ⟨p.1.trans_le b,p.2.1.trans a,c,p.2.2.2.trans ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  exact add_le_add (mul_self_le_mul_self p.2.1 a) (mul_self_le_mul_self p.1.le b)

theorem band_margin {r Y a : ℝ} {d : ℂ → ℝ}
    (cont : ContinuousOn d (band r Y)) (strict : ∀ z ∈ band r Y, d z < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ band r Y, d z + ε < a := by
  by_cases h : (band r Y).Nonempty
  · obtain ⟨z,u,v⟩ := (compact_band r Y).exists_isMaxOn h cont
    have b := strict z u
    refine ⟨(a-d z)/2,by linarith,fun y hy => ?_⟩
    have t : d y ≤ d z := v hy
    linarith
  exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩

end
end Theory.SelfDualCorner
