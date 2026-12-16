import FromAxioms.WeakTranslationMoment

/-!
# The scalar first moment of a product of unitaries

Finite spectral first moments suffice even when the generator is
unbounded. A weak product rule accounts for both factors without
requiring their derivatives on a shared operator domain.
-/
namespace FromAxioms.CutEntropy
open Filter Topology Asymptotics Set Real MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V W : ℝ → UnitaryOp H} {x : H} {E F : ℝ}

theorem Energy.error {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0)
    (h : HasDerivAt g 0 0) (b : ∀ t, |f t| ≤ g t) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  simp only [hf,hg,sub_zero,smul_zero] at h ⊢
  exact (isBigO_of_le _ (fun t => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (b t).trans (le_abs_self _))).trans_isLittleO h

theorem Energy.product (h : Energy U x E) (k : Energy V x F)
    (u : U 0 x = x) (v : V 0 x = x) (w : ∀ t, W t x = U t (V t x)) :
    Energy W x (E+F) := by
  let f := fun t => amp (W t) x - (amp (U t) x + amp (V t) x) + ⟪x,x⟫
  let g := fun t => ‖U t x-x‖^2 + ‖V t x-x‖^2
  have bound (t) : ‖f t‖ ≤ g t := by
    have eq : f t = ⟪(U t).symm x-x,V t x-x⟫ := by
      simp only [inner_sub_left,inner_sub_right,LinearIsometryEquiv.inner_map_eq_flip,
        LinearIsometryEquiv.symm_symm,f,amp,w]
      ring
    have e : ‖(U t).symm x-x‖ = ‖U t x-x‖ := by
      rw [← (U t).norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    rw [eq]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [e]
    unfold g
    nlinarith [sq_nonneg (‖U t x-x‖ - ‖V t x-x‖)]
  have hf : f 0 = 0 := by simp only [f,amp,w,v,u]; ring
  have hg : g 0 = 0 := by simp [g,u,v]
  have dg : HasDerivAt g 0 0 := by simpa only [zero_add] using! h.square.add k.square
  constructor
  · have dr := Energy.error (f:=fun t => (f t).re) (by rw [hf];rfl) hg dg
      (fun t => (Complex.abs_re_le_norm _).trans (bound t))
    convert! ((dr.add (h.re.add k.re)).sub_const ⟪x,x⟫.re) using 1
    · ext t
      simp only [f,Pi.add_apply,Complex.add_re,Complex.sub_re]
      ring
    · ring
  have di := Energy.error (f:=fun t => (f t).im) (by rw [hf];rfl) hg dg
    (fun t => (Complex.abs_im_le_norm _).trans (bound t))
  convert! ((di.add (h.im.add k.im)).sub_const ⟪x,x⟫.im) using 1
  · ext t
    simp only [f,Pi.add_apply,Complex.add_im,Complex.sub_im]
    ring
  · ring

theorem Energy.time (h : Energy U x E) {f : ℝ → ℝ} {k : ℝ} (h0 : f 0 = 0)
    (df : HasDerivAt f k 0) : Energy (fun t => U (f t)) x (E*k) := by
  have hd : HasDerivAt (fun t => (amp (U t) x).re) 0 (f 0) := h0.symm ▸ h.re
  have hm : HasDerivAt (fun t => (amp (U t) x).im) E (f 0) := by rw [h0]; exact h.im
  exact ⟨by simpa only [zero_mul] using! hd.comp 0 df,hm.comp 0 df⟩

/-- The spectral measure of the vector need only have a finite
absolute first moment. Its support can have either sign. -/
theorem Energy.spectral {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun p : ℝ => p) ν)
    (hr : ∀ t, (amp (U t) x).re = ∫ p, cos (p*t) ∂ν)
    (hi : ∀ t, (amp (U t) x).im = ∫ p, sin (p*t) ∂ν) :
    Energy U x (∫ p, p ∂ν) := by
  have h₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t p : ℝ => cos (p*t)) (F':=fun t p => -sin (p*t)*p) (x₀:=(0:ℝ))
    univ_mem (.of_forall fun t => (show Continuous (fun p => cos (p*t)) by fun_prop).aestronglyMeasurable)
    (by simp)
    (by simp; fun_prop) (ae_of_all _ fun p t _ => by
      rw [norm_mul,norm_neg]; exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact abs_sin_le_one _)) h.norm
    (ae_of_all _ fun p t _ => (hasDerivAt_cos _).comp t (hasDerivAt_const_mul p))
  have h₂ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t p : ℝ => sin (p*t)) (F':=fun t p => cos (p*t)*p) (x₀:=(0:ℝ))
    univ_mem (.of_forall fun t => (show Continuous (fun p => sin (p*t)) by fun_prop).aestronglyMeasurable)
    (by simp) (by simp; fun_prop) (ae_of_all _ fun p t _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact abs_cos_le_one _)) h.norm
    (ae_of_all _ fun p t _ => (hasDerivAt_sin _).comp t (hasDerivAt_const_mul p))
  exact ⟨by simpa [hr] using! h₁.2,by simpa [hi] using! h₂.2⟩
end
end FromAxioms.CutEntropy
