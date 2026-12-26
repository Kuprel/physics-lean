import math.GaussianVertex

/-!
# Two independent Gaussian interiors with a shared boundary

For linear probes of a centered Gaussian, vanishing cross covariances
give independence. Equal interior covariance matrices then turn the
reflected integral into an integral of squared norms, even for complex
observables.
-/
namespace Theory.GaussianInteriors
open GaussianVertex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section

variable {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  [Fintype I] [Fintype J]

abbrev bundle (X : I → StrongDual ℝ E) : E →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi X

theorem independent (X : I → StrongDual ℝ E) (Y : J → StrongDual ℝ E)
    (h : ∀ i j, cov[X i,Y j; μ] = 0) : IndepFun (bundle X) (bundle Y) μ := by
  apply HasGaussianLaw.indepFun_of_covariance_eval (X := fun i => ⇑(X i))
    (Y := fun j => ⇑(Y j)) _ h
  change HasGaussianLaw ⇑((bundle X).prod (bundle Y)) μ
  exact IsGaussian.hasGaussianLaw ((bundle X).prod (bundle Y)).continuous.aemeasurable

theorem identical (h : Centered μ) (X Y : I → StrongDual ℝ E)
    (c : ∀ i j, cov[X i,X j; μ] = cov[Y i,Y j; μ]) :
    μ.map (bundle X) = μ.map (bundle Y) := by
  classical
  apply Measure.ext_of_charFunDual
  ext1 L
  rw [charFunDual_map,charFunDual_map,IsGaussian.charFunDual_eq,IsGaussian.charFunDual_eq,
    integral_complex_ofReal,integral_complex_ofReal,h,h]
  let a := fun i => L (Pi.single i 1)
  have v (Z : I → StrongDual ℝ E) :
      Var[⇑(L.comp (bundle Z)); μ] = ∑ i, ∑ j, a i * (a j * cov[Z i,Z j; μ]) := by
    have e : ⇑(L.comp (bundle Z)) = fun x => ∑ i, a i * Z i x := by
      ext1 x
      rw [ContinuousLinearMap.comp_apply,← Finset.univ_sum_single (bundle Z x),map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change L (Pi.single i (Z i x)) = _
      rw [← mul_one (Z i x),← smul_eq_mul,Pi.single_smul',map_smul,smul_eq_mul]
      unfold a
      ring
    have lp (i) := (IsGaussian.memLp_dual μ (Z i) 2 (by simp)).const_mul (a i)
    rw [← covariance_self (L.comp (bundle Z)).measurable.aemeasurable,e,
      covariance_fun_sum_fun_sum lp lp]
    simp_rw [covariance_const_mul_left,covariance_const_mul_right]
  rw [v,v]
  simp_rw [c]

theorem split (h : Centered μ) (X Y : I → StrongDual ℝ E) (B : J → StrongDual ℝ E)
    (c : ∀ i j, cov[X i,X j; μ] = cov[Y i,Y j; μ])
    (xy : ∀ i j, cov[X i,Y j; μ] = 0)
    (xb : ∀ i j, cov[X i,B j; μ] = 0) (yb : ∀ i j, cov[Y i,B j; μ] = 0) :
    μ.map ((bundle B).prod ((bundle X).prod (bundle Y))) =
      (μ.map (bundle B)).prod ((μ.map (bundle X)).prod (μ.map (bundle X))) := by
  let both := Sum.elim X Y
  have a : IndepFun (bundle B) (bundle both) μ := by
    apply independent
    intro j i
    rw [covariance_comm]
    cases i with
    | inl i => exact xb i j
    | inr i => exact yb i j
  have r : IndepFun (bundle B) ((bundle X).prod (bundle Y)) μ :=
    a.comp (φ := id) (ψ := fun z : (I ⊕ I) → ℝ => (fun i : I => z (.inl i),fun i : I => z (.inr i)))
      measurable_id (by fun_prop)
  have eq := IndepFun.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop) r
  have eq' := IndepFun.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
    (independent X Y xy)
  rw [← identical h X Y c] at eq'
  exact eq.trans (congrArg (μ.map (bundle B)).prod eq')

theorem positive (h : Centered μ) (X Y : I → StrongDual ℝ E) (B : J → StrongDual ℝ E)
    (c : ∀ i j, cov[X i,X j; μ] = cov[Y i,Y j; μ])
    (xy : ∀ i j, cov[X i,Y j; μ] = 0)
    (xb : ∀ i j, cov[X i,B j; μ] = 0) (yb : ∀ i j, cov[Y i,B j; μ] = 0)
    (F : (J → ℝ) → (I → ℝ) → ℂ) (hm : Measurable (Function.uncurry F))
    (hi : Integrable (fun x => conj (F (bundle B x) (bundle X x)) * F (bundle B x) (bundle Y x)) μ) :
    0 ≤ (∫ x, conj (F (bundle B x) (bundle X x)) * F (bundle B x) (bundle Y x) ∂μ).re := by
  let G := fun p : (J → ℝ) × (I → ℝ) × (I → ℝ) => conj (F p.1 p.2.1) * F p.1 p.2.2
  let L := (bundle B).prod ((bundle X).prod (bundle Y))
  have hg : Measurable G :=
    (Complex.continuous_conj.measurable.comp (hm.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (hm.comp (measurable_fst.prodMk measurable_snd.snd))
  have a : Integrable G (μ.map L) :=
    (integrable_map_measure hg.aestronglyMeasurable L.measurable.aemeasurable).mpr hi
  change 0 ≤ (∫ x, G (L x) ∂μ).re
  rw [← integral_map L.measurable.aemeasurable hg.aestronglyMeasurable]
  have eq := split h X Y B c xy xb yb
  unfold L at a ⊢
  rw [eq] at a ⊢
  rw [integral_prod G a]
  change 0 ≤ RCLike.re (∫ b, ∫ p, G (b,p) ∂(μ.map (bundle X)).prod (μ.map (bundle X))
    ∂μ.map (bundle B))
  rw [← integral_re a.integral_prod_left]
  apply integral_nonneg_of_ae
  filter_upwards [a.prod_right_ae] with b hb
  rw [integral_prod _ hb]
  simp only [G,integral_const_mul,integral_mul_const,integral_conj]
  rw [Complex.conj_mul',← Complex.ofReal_pow]
  exact sq_nonneg _

end
end Theory.GaussianInteriors
