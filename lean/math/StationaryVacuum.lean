import math.TranslationSpectrum

/-!
# The zero-energy component of a translation representation

Restriction to the joint zero set gives a fixed vector. Its squared norm
is exactly the spectral weight there. Positivity of the generators alone
does not require this set to carry any mass.
-/

namespace Theory.TranslationSpectrum
noncomputable section
open MeasureTheory Filter SpectralCharacters
open scoped ENNReal InnerProductSpace

variable {P H B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] [CompleteSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def zeroBand (d : B → StrongDual ℝ P) : Set P := ⋂ b, {p | d b p = 0}

omit [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] [CompleteSpace P] in
theorem closed_zeroBand (d : B → StrongDual ℝ P) : IsClosed (zeroBand d) :=
  isClosed_iInter fun b => isClosed_eq (d b).continuous continuous_const

namespace Data
variable (D : Data P H) (d : B → StrongDual ℝ P)

/-- The set of energy readings present in the representation. -/
def readings (L : StrongDual ℝ P) : Set ℝ := ⋃ x, L '' (D.μ x).support

omit [BorelSpace P] [CompleteSpace P] [CompleteSpace H] in
theorem ae_readings (L : StrongDual ℝ P) (x : H) :
    ∀ᵐ p ∂D.μ x, L p ∈ D.readings L := by
  filter_upwards [Measure.support_mem_ae] with p hp
  exact Set.mem_iUnion.mpr ⟨x,Set.mem_image_of_mem L hp⟩

/-- A sharp energy gives a phase. For zero energy the phase is one. -/
theorem sharp_translation (x : H) (L : StrongDual ℝ P) (E : ℝ)
    (sharp : ∀ᵐ p ∂D.μ x, L p = E) (t : ℝ) :
    D.T (t • L) x = Complex.exp (↑(t * E) * Complex.I) • x := by
  obtain ⟨F,hF,_,_⟩ := D.cyclic x
  let a := Complex.exp (↑(t * E) * Complex.I)
  have h : vec (D.μ x) (t • L) = a • vec (D.μ x) 0 := by
    apply Lp.ext
    filter_upwards [vec_ae (μ := D.μ x) (t • L), Lp.coeFn_smul a (vec (D.μ x) 0),
      vec_ae (μ := D.μ x) 0, sharp] with p h₁ h₂ h₃ hp
    rw [h₁,h₂,Pi.smul_apply,h₃]
    simp [e,hp,a]
  rw [← hF,h,map_smul,hF,D.zero]

/-- A nonnegative integrable energy with zero mean vanishes almost everywhere. -/
theorem stationary_of_zero_mean (x : H) (L : StrongDual ℝ P)
    (pos : ∀ᵐ p ∂D.μ x, 0 ≤ L p) (finite : Integrable L (D.μ x))
    (mean : ∫ p, L p ∂D.μ x = 0) (t : ℝ) : D.T (t • L) x = x := by
  have h := (integral_eq_zero_iff_of_nonneg_ae pos finite).mp mean
  simpa using D.sharp_translation x L 0 h t

/-- Characterize fixed vectors even for an uncountable family of clocks. -/
theorem stationary_iff (x : H) :
    (∀ b (t : ℝ), D.T (t • d b) x = x) ↔ ∀ᵐ p ∂D.μ x, p ∈ zeroBand d := by
  constructor
  · intro fixed
    obtain ⟨F,hF,_,_⟩ := D.cyclic x
    filter_upwards [Measure.support_mem_ae] with p hp
    apply Set.mem_iInter.mpr
    intro b
    have char (t : ℝ) : e (t • d b) p = 1 := by
      have h : vec (D.μ x) (t • d b) = vec (D.μ x) 0 := by
        apply F.injective
        rw [hF,hF,fixed,D.zero]
      apply Measure.support_subset_of_isClosed
        (isClosed_eq (continuous_e (t • d b)) (continuous_const (y := (1 : ℂ)))) _ hp
      change ∀ᵐ q ∂D.μ x, e (t • d b) q = 1
      filter_upwards [vec_ae (μ := D.μ x) (t • d b), vec_ae (μ := D.μ x) 0] with q a c
      rw [h,c] at a
      simpa [e] using a.symm
    change d b p = 0
    by_contra hn
    have h := char (Real.pi / d b p)
    rw [e,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,Complex.exp_pi_mul_I] at h
    norm_num at h
  · intro h b t
    have hz : ∀ᵐ p ∂D.μ x, d b p = 0 := h.mono fun _ hp => Set.mem_iInter.mp hp b
    simpa using D.sharp_translation x (d b) 0 hz t

/-- Keep just the zero-frequency part of the given vector in its cyclic space. -/
def ground (x : H) : H :=
  (D.cyclic x).choose
    (indicatorConstLp 2 (closed_zeroBand d).measurableSet (measure_ne_top _ _) (1 : ℂ))

theorem ground_measure (x : H) :
    D.μ (D.ground d x) = (D.μ x).restrict (zeroBand d) := by
  have h := (closed_zeroBand d).measurableSet
  let f : Lp ℂ 2 (D.μ x) := indicatorConstLp 2 h (measure_ne_top _ _) (1 : ℂ)
  change D.μ ((D.cyclic x).choose f) = _
  rw [(D.cyclic x).choose_spec.2.2,distribution,← withDensity_indicator_one h]
  apply withDensity_congr_ae
  have a : ⇑f =ᵐ[D.μ x] (zeroBand d).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [a] with p hp
  by_cases m : p ∈ zeroBand d <;> simp [weight,hp,m]

theorem ground_stationary (x : H) : ∀ b (t : ℝ), D.T (t • d b) (D.ground d x) = D.ground d x := by
  apply (D.stationary_iff d _).mpr
  rw [D.ground_measure]
  exact ae_restrict_mem (closed_zeroBand d).measurableSet

theorem ground_norm_sq (x : H) : ‖D.ground d x‖ ^ 2 = (D.μ x).real (zeroBand d) := by
  rw [← D.mass,D.ground_measure,Measure.real_def,Measure.restrict_apply_univ,Measure.real_def]

theorem ground_ne_zero_iff (x : H) : D.ground d x ≠ 0 ↔ 0 < D.μ x (zeroBand d) := by
  rw [pos_iff_ne_zero,Ne,Ne, ← D.null_iff, ← D.ground_norm_sq]
  simp

theorem ground_eq_self_iff (x : H) :
    D.ground d x = x ↔ ∀ b (t : ℝ), D.T (t • d b) x = x := by
  constructor
  · intro h
    simpa only [h] using D.ground_stationary d x
  · intro fixed
    have hv := (D.stationary_iff d x).mp fixed
    let f : Lp ℂ 2 (D.μ x) :=
      indicatorConstLp 2 (closed_zeroBand d).measurableSet (measure_ne_top _ _) (1 : ℂ)
    have a : ⇑f =ᵐ[D.μ x] (zeroBand d).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    have h : f = vec (D.μ x) 0 := by
      apply Lp.ext
      filter_upwards [a,vec_ae (μ := D.μ x) 0,hv] with p h₁ h₂ hp
      simp [h₁,h₂,hp,e]
    change (D.cyclic x).choose f = x
    rw [h,(D.cyclic x).choose_spec.1,D.zero]

/-- A nontrivial stationary vector exists precisely when some preparation
places positive weight on the common zero set. -/
theorem exists_stationary_iff :
    (∃ y : H, y ≠ 0 ∧ ∀ b (t : ℝ), D.T (t • d b) y = y) ↔
      ∃ x : H, 0 < D.μ x (zeroBand d) := by
  constructor
  · rintro ⟨y,h,stationary⟩
    exact ⟨y,(D.ground_ne_zero_iff d y).mp (by rwa [(D.ground_eq_self_iff d y).mpr stationary])⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(D.ground_ne_zero_iff d x).mpr h,D.ground_stationary d x⟩
/-- Normalization only changes the length of the zero-energy component. -/
def vacuum (x : H) : H := ((‖D.ground d x‖ : ℂ)⁻¹) • D.ground d x

theorem vacuum_stationary (x : H) (b : B) (t : ℝ) :
    D.T (t • d b) (D.vacuum d x) = D.vacuum d x := by
  rw [vacuum,map_smul,D.ground_stationary]

theorem vacuum_norm (x : H) (weight : 0 < D.μ x (zeroBand d)) : ‖D.vacuum d x‖ = 1 := by
  have h := (D.ground_ne_zero_iff d x).mpr weight
  rw [vacuum,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

end Data
end
end Theory.TranslationSpectrum
