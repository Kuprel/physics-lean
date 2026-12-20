import math.SectionApproximation
import math.WilsonPrediction

/-!
# Continuous least squares from two observations

Write the conditional mean as a continuous kernel of two observations.
A cover of its sections gives a finite predictor with a quantitative
bound on the square budget. Even without a uniform budget estimate,
compactness lets the scores approach the optimal score in each box.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Set MeasureTheory
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)

def fitted (S : Set I) (f : C(I → G,ℂ)) : C(I → G,ℂ) :=
  let R := resample μ D p S
  ⟨fun x => ⟨R (realPart f) x,R (imagPart f) x⟩,
    Complex.equivRealProdCLM.symm.continuous.comp
      ((R (realPart f)).continuous.prodMk (R (imagPart f)).continuous)⟩

theorem fitted_walls [μ.IsMulRightInvariant] {S W : Set I}
    (l : LocalRatio D S (S ∪ W)) {f : C(I → G,ℂ)}
    (v : ∀ x y, EqOn x y (S ∪ W) → f x = f y) :
    ∀ x y, EqOn x y W → fitted μ p S f x = fitted μ p S f y := by
  intro x y h
  apply Complex.ext
  · exact wall_projection μ D p l (f := realPart f)
      (fun a b e => congrArg Complex.re (v a b e)) x y h
  · exact wall_projection μ D p l (f := imagPart f)
      (fun a b e => congrArg Complex.im (v a b e)) x y h

theorem fitError_integral (S : Set I) (f a : C(I → G,ℂ)) :
    fitError μ p S f a = ∫ x, ‖fitted μ p S f x - a x‖^2 ∂tilt μ D := by
  dsimp only [fitError,partError]
  rw [← map_add,← integral_tilt μ D p]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply]
  rfl

theorem fitError_uniform {S : Set I} {f a : C(I → G,ℂ)} {r : ℝ}
    (e : ∀ x, ‖fitted μ p S f x - a x‖ ≤ r) :
    fitError μ p S f a ≤ r^2 := by
  have := tilt_prob μ D p
  rw [fitError_integral]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have b (x) : ‖‖fitted μ p S f x - a x‖^2‖ ≤ r^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (e x) _
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (tilt μ D) b)

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {S : Set I} {f : C(I → G,ℂ)}
  (P : C(I → G,X)) (T : C(I → G,I → G)) (F : C(X × X,ℂ))
  (h : ∀ x, F (P x,P (T x)) = fitted μ p S f x)

include h in
theorem fit_from_sections {n : ℕ} (b : Fin n → C(X,ℂ)) {r : ℝ}
    (cover : ∀ x, ∃ i, dist (F.curry x) (b i) < r) :
    ∃ a : Fin n → C(X,ℂ), (∀ x, ∑ i, ‖a i x‖^2 ≤ 1) ∧
      fitError μ p S f (predict T (fun i => (a i).comp P) (fun i => (b i).comp P)) ≤ r^2 := by
  obtain ⟨a,u,v⟩ := SectionApproximation.interpolate F b cover
  refine ⟨a,u,fitError_uniform μ p fun x => ?_⟩
  rw [← h]
  simpa only [predict,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    ContinuousMap.comp_apply] using v (P x) (P (T x))

include h in
theorem finite_fit {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (a b : Fin n → C(X,ℂ)), (∀ x, ∑ i, ‖a i x‖^2 ≤ 1) ∧
      (∀ y, ∑ i, ‖b i y‖^2 ≤ n * ‖F‖^2) ∧
      fitError μ p S f (predict T (fun i => (a i).comp P) (fun i => (b i).comp P)) ≤ r^2 := by
  obtain ⟨n,b,w,c⟩ := SectionApproximation.finite_sections F hr
  obtain ⟨a,u,v⟩ := fit_from_sections μ p P T F h b c
  exact ⟨n,a,b,u,fun y => by simpa using SectionApproximation.section_budget F w y,v⟩

end
end
end Theory.WilsonResampling
