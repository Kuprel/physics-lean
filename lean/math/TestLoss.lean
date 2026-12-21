import math.MatrixTests
import math.WallProjection

/-!
# A squared error guarantee for finite polynomial tests

The observation map forgets inaccessible coordinates. It need not
preserve the law. The exact predictor must factor through that map.
-/
namespace Theory.MatrixTests
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonResampling

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f P a : C(X,ℂ)}

omit [CompactSpace X] [BorelSpace X] in
theorem bound {δ : ℝ} (h : ∀ x, ‖a x‖ ≤ δ) : moment μ a a ≤ δ^2 := by
  rw [moment]
  refine (Complex.re_le_norm _).trans ?_
  have q : ∀ᵐ x ∂μ, ‖a x * star (a x)‖ ≤ δ^2 := by
    filter_upwards with x
    rw [norm_mul,norm_star,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) _
  simpa using norm_integral_le_of_norm_le_const q

theorem quality {A : C(X,X)} (fixP : P.comp A = P)
    (p : moment μ f P = moment μ P P)
    (q : moment μ f (a.comp A) = moment μ P (a.comp A)) :
    score μ f P - score μ f (a.comp A) ≤ dist P a ^ 2 := by
  rw [WallProjection.residual p q]
  apply bound
  intro x
  have e := DFunLike.congr_fun fixP x
  simp only [ContinuousMap.comp_apply] at e
  rw [ContinuousMap.sub_apply,ContinuousMap.comp_apply,← e,← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (A x)

theorem approximate (v : ι → C(X,ℂ))
    (sep : ∀ x y, (∀ i, v i x = v i y) → x = y)
    {A : C(X,X)} (fixP : P.comp A = P) (p : moment μ f P = moment μ P P)
    (q : ∀ a : C(X,ℂ), moment μ f (a.comp A) = moment μ P (a.comp A))
    {r : ℝ} (h : r < score μ f P) :
    ∃ t : Test ι, r < score μ f ((eval v t).comp A) := by
  obtain ⟨t,e⟩ := (dense v sep).exists_dist_lt P (Real.sqrt_pos.mpr (sub_pos.mpr h))
  have w := pow_lt_pow_left₀ e (dist_nonneg) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (sub_nonneg.mpr h.le)] at w
  exact ⟨t,by linarith only [(quality fixP p (q (eval v t))).trans_lt w]⟩

end
end Theory.MatrixTests
