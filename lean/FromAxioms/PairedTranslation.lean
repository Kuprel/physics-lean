import FromAxioms.FourierMoment

/-!
# Translation energy of complementary local operations

For W a forward translation, U on the right and V on the left, write
a = (W U* W*) U x and b = V* W V x. The distance from a to b is the
translation increment of UVx. The imaginary part of the two individual
amplitudes therefore has a sum of order t whenever x and UVx have
Lipschitz translation orbits. Positive translation spectrum gives both
individual first moments by integration and Fatou.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ComplexInnerProductSpace

theorem moment_of_linear_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    (e : Integrable (fun p => exp (-p)) ν)
    {C : ℝ} (hc : 0 ≤ C) (b : ∀ t, 0 ≤ t → |sineTransform ν t| ≤ C*t) :
    Integrable (fun p => p) ν := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have l : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall pos⟩
  have h (n) := average_sine (pos n) ν
  have k {t : ℝ} (ht : 0 < t) : averageSlope (sineTransform ν) t ≤ C := by
    have a : ‖∫ s in (0:ℝ)..t, sineTransform ν s‖ ≤ C*t*|t-0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le ht.le] at hs
      rw [Real.norm_eq_abs]
      exact (b s hs.1.le).trans (mul_le_mul_of_nonneg_left hs.2 hc)
    rw [sub_zero,abs_of_pos ht,mul_assoc,← sq,Real.norm_eq_abs] at a
    exact (div_le_iff₀ (pow_pos ht 2)).mpr ((le_abs_self _).trans a)
  have m : Integrable (fun p : ℝ => p/2) ν := by
    refine integrable_of_tendsto (G:=fun n => averageSin (δ n))
      (.of_forall fun p => ?_) (fun n => (h n).1.aestronglyMeasurable) ?_
    · have a : HasDerivAt (fun t => sin (p*t)) p 0 := by
        simpa using! (hasDerivAt_sin _).comp 0 (hasDerivAt_const_mul p)
      exact (average_limit (by fun_prop) (by simp) a).comp l
    refine ne_of_lt (lt_of_le_of_lt (liminf_le_of_frequently_le ?_)
      (ENNReal.ofReal_lt_top (r:=C + ∫ p, 2*exp (-p) ∂ν)))
    refine Eventually.frequently (.of_forall fun n => ?_)
    rw [← ofReal_integral_norm_eq_lintegral_enorm (h n).1]
    apply ENNReal.ofReal_le_ofReal
    have a := integral_mono (h n).1.norm ((h n).1.add (e.const_mul 2)) (sine_tail (pos n))
    rw [integral_add' (h n).1 (e.const_mul 2),(h n).2] at a
    exact a.trans (add_le_add_left (k (pos n)) _)
  simpa using m.mul_const 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem paired_bound (W U V : UnitaryOp H) (x : H)
    (hu : Function.Commute U V) (ht : Function.Commute (shift W U) V) :
    |(amp W (U x)).im + (amp W (V x)).im| ≤
      ‖x‖ * (‖W x-x‖ + ‖W (U (V x))-U (V x)‖) := by
  let a := shift W U (U x)
  let b := V.symm (W (V x))
  have na : ‖a‖ = ‖x‖ := by simp [a,shift]
  have d : ‖b-a‖ = ‖W (U (V x))-U (V x)‖ := by
    rw [← V.norm_map,map_sub,show V b = W (V x) from V.apply_symm_apply _,
      show V a = shift W U (U (V x)) by rw [hu x,ht]]
    rw [shift,← W.symm.norm_map,map_sub,LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply,← U.norm_map,map_sub,
      LinearIsometryEquiv.apply_symm_apply,← W.norm_map (U (V x) - _),map_sub,
      LinearIsometryEquiv.apply_symm_apply]
  have e : (amp W (U x)).im + (amp W (V x)).im =
      (⟪a,W x-x⟫ + ⟪x,b-a⟫).im := by
    have j : ⟪x,b⟫ = amp W (V x) := by
      rw [← V.inner_map_map,show V b = _ from V.apply_symm_apply _];rfl
    rw [inner_sub_right,inner_sub_right,j,show ⟪a,W x⟫ = _ from shifted W U x,
      ← inner_conj_symm x a]
    simp only [Complex.add_im,Complex.sub_im,Complex.conj_im]
    ring
  rw [e,mul_add]
  refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [na])
  exact (norm_inner_le_norm _ _).trans_eq (by rw [d])

def LinearOrbit (Z : ℝ → UnitaryOp H) (x : H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖Z t x - x‖ ≤ C*t

structure TranslationLaw (Z : ℝ → UnitaryOp H) (x : H) where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  support : ∀ᵐ p ∂μ, 0 ≤ p
  re : ∀ t, (amp (Z t) x).re = ∫ p, cos (p*t) ∂μ
  im : ∀ t, (amp (Z t) x).im = ∫ p, sin (p*t) ∂μ

variable {Z : ℝ → UnitaryOp H} {U V : UnitaryOp H} {x : H}

theorem TranslationLaw.tail (q : TranslationLaw Z x) :
    Integrable (fun p => exp (-p)) q.μ := by
  let := q.finite
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [q.support] with p hp
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr hp)

theorem TranslationLaw.energy (q : TranslationLaw Z x) (b : LinearOrbit Z x) :
    ∃ e, Energy Z x e := by
  let := q.finite
  obtain ⟨C,hc,h⟩ := b
  refine ⟨_,Energy.spectral (moment_of_linear_bound q.tail
    (mul_nonneg (norm_nonneg x) hc) ?_) q.re q.im⟩
  intro t ht
  have e : sineTransform q.μ t = ⟪x,Z t x-x⟫.im := by
    rw [sineTransform,← q.im,amp,inner_sub_right,Complex.sub_im,
      show ⟪x,x⟫.im = 0 from inner_self_im (𝕜:=ℂ) x,sub_zero]
  rw [e,mul_assoc]
  exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)))

theorem paired_energy (hu : Function.Commute U V)
    (ht : ∀ t, 0 ≤ t → Function.Commute (shift (Z t) U) V)
    (x₀ : LinearOrbit Z x) (x₁ : LinearOrbit Z (U (V x)))
    (q : TranslationLaw Z (U x)) (r : TranslationLaw Z (V x)) :
    (∃ f, Energy Z (U x) f) ∧ ∃ g, Energy Z (V x) g := by
  let := q.finite
  let := r.finite
  obtain ⟨C,hc,h⟩ := x₀
  obtain ⟨D,hd,k⟩ := x₁
  have b : Integrable (fun p : ℝ => p) (q.μ+r.μ) := by
    apply moment_of_linear_bound (q.tail.add_measure r.tail)
      (mul_nonneg (norm_nonneg x) (add_nonneg hc hd))
    intro t h₀
    have m (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (fun p => sin (p*t)) ν :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
    rw [sineTransform,integral_add_measure (m _) (m _),← q.im,← r.im,mul_assoc,add_mul]
    exact (paired_bound _ _ _ _ hu (ht t h₀)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (h t h₀) (k t h₀)) (norm_nonneg _))
  obtain ⟨i,j⟩ := integrable_add_measure.mp b
  exact ⟨⟨_,Energy.spectral i q.re q.im⟩,⟨_,Energy.spectral j r.re r.im⟩⟩

end
end FromAxioms.CutEntropy
