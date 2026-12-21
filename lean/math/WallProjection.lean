import math.WilsonPrediction

/-!
# Orthogonality from the Wilson prediction problem

A score maximizer predicts every available linear test correctly.
We work with continuous complex detectors and their real inner product.
This avoids a choice of versions of conditional expectations.
-/
namespace Theory.WallProjection
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonPairing WilsonResampling
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {f P R a : C(X,ℂ)}

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem symmetry (x y : C(X,ℂ)) : moment μ x y = moment μ y x := by
  unfold moment
  conv_lhs => rw [← Complex.conj_re,← integral_conj]
  simp only [Complex.star_def,map_mul,starRingEnd_self_apply,mul_comm]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem pairing (x y : C(X,ℂ)) : moment μ x y = reflect μ (ContinuousMap.id _) y x := by
  simp only [moment,reflect,ContinuousMap.id_apply,mul_comm]

theorem positive (x : C(X,ℂ)) : 0 ≤ moment μ x x := by
  have e : moment μ x x = ∫ u, ‖x u‖^2 ∂μ := by
    unfold moment
    have a : Integrable (fun u => x u * star (x u)) μ := by
      simpa only [ContinuousMap.id_apply,mul_comm] using prod_int μ (ContinuousMap.id _) x x
    rw [← RCLike.re_eq_complex_re,← integral_re a]
    apply integral_congr_ae
    filter_upwards with u
    rw [RCLike.re_eq_complex_re,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [e]
  exact integral_nonneg fun _ => sq_nonneg _

theorem no_linear {x y : ℝ} (p : 0 ≤ y) (h : ∀ t : ℝ, 2*t*x ≤ t^2*y) : x = 0 := by
  have u := h (x/(y+1))
  have d : 0 < y+1 := by positivity
  field_simp at u
  by_contra ne
  nlinarith [mul_nonneg (sq_nonneg x) p,sq_pos_of_ne_zero ne]

theorem normal (h : ∀ t : ℝ, score μ f (P-t • a) ≤ score μ f P) :
    moment μ f a = moment μ P a := by
  refine (sub_eq_zero.mp (no_linear (positive (μ := μ) a) ?_)).symm
  intro t
  have e := h t
  have s := symmetry (μ := μ) P a
  simp only [score,pairing,sub_left,sub_right,scale_left,scale_right] at e s ⊢
  linarith only [e,congrArg (fun z => t*z) s]

theorem residual (p : moment μ f P = moment μ P P) (q : moment μ f a = moment μ P a) :
    score μ f P - score μ f a = moment μ (P-a) (P-a) := by
  rw [score,score,p,q]
  have e := symmetry (μ := μ) P a
  simp only [pairing,sub_left,sub_right] at e ⊢
  linarith

theorem optimal (p : moment μ f P = moment μ P P) (q : moment μ f a = moment μ P a) :
    score μ f a ≤ score μ f P :=
  sub_nonneg.mp ((residual p q).symm ▸ positive (μ := μ) (P-a))

theorem nested (p : moment μ f P = moment μ P P) (q : moment μ f R = moment μ P R)
    (r : moment μ f R = moment μ R R) (s : moment μ f a = moment μ R a) :
    score μ f P - score μ f a =
      moment μ (P-R) (P-R) + moment μ (R-a) (R-a) := by
  rw [← residual p q,← residual r s]
  ring

end
end Theory.WallProjection
