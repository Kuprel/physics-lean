import FromAxioms.SpectralCharacters

/-!
# Spectral localization from scalar momentum probabilities

Assume the positive finite measures specified by the spectral condition on
translations. The ability to project a state onto a measurable momentum
set is a conclusion. No multiplicity or wavefunction model is assumed.
-/

namespace FromAxioms.TranslationSpectrum
open MeasureTheory Filter CyclicIsometry SpectralCharacters
open scoped ENNReal InnerProductSpace
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Data (X H : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : StrongDual ℝ X → (H ≃ₗᵢ[ℂ] H)
  zero : ∀ y, T 0 y = y
  add : ∀ L K y, T (L + K) y = T L (T K y)
  μ : H → Measure X
  finite : ∀ y, IsFiniteMeasure (μ y)
  spectral : ∀ y L, charFunDual (μ y) L = inner ℂ y (T L y)

attribute [instance] Data.finite
namespace Data
variable (D : Data X H)

omit [SecondCountableTopology X] [CompleteSpace X] [BorelSpace X] in
theorem mass (x : H) : (D.μ x).real Set.univ = ‖x‖^2 := by
  have h := D.spectral x 0
  rw [D.zero,inner_self_eq_norm_sq_to_K,charFunDual_apply] at h
  simpa [Measure.real_def, -Complex.ofReal_pow, ← Complex.ofReal_pow] using congrArg Complex.re h

omit [SecondCountableTopology X] [CompleteSpace X] in
theorem gram_eq (x : H) (K L : StrongDual ℝ X) :
    inner ℂ (vec (D.μ x) K) (vec (D.μ x) L) = inner ℂ (D.T K x) (D.T L x) := by
  rw [gram,D.spectral,← (D.T K).inner_map_map, ← D.add,add_sub_cancel]

variable [CompleteSpace H]

/-- Realize the translation orbit of any state by Fourier multiplication. -/
theorem cyclic (x : H) : ∃ F : Lp ℂ 2 (D.μ x) →ₗᵢ[ℂ] H,
    (∀ L, F (vec (D.μ x) L) = D.T L x) ∧
    (∀ L f, F (rotate L f) = D.T L (F f)) ∧
    ∀ f, D.μ (F f) = distribution f := by
  obtain ⟨F,hF⟩ := extension _ _ total (D.gram_eq x)
  have eq (L : StrongDual ℝ X) (f : Lp ℂ 2 (D.μ x)) :
      F (rotate L f) = D.T L (F f) := by
    apply determine (A := F.comp (rotate L)) (B := (D.T L).toLinearIsometry.comp F) total
    intro K
    change F (rotate L (vec (D.μ x) K)) = D.T L (F (vec (D.μ x) K))
    rw [rotate_vec,hF,hF,D.add]
  refine ⟨F,hF,eq,fun f => ?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [D.spectral,characteristic,← eq, F.inner_map_map]

theorem restrict (x : H) {A : Set X} (h : MeasurableSet A) :
    ∃ y, D.μ y = (D.μ x).restrict A := by
  obtain ⟨F,_,_,e⟩ := D.cyclic x
  let f : Lp ℂ 2 (D.μ x) := indicatorConstLp 2 h (measure_ne_top _ _) (1:ℂ)
  refine ⟨F f,?_⟩
  rw [e,distribution,← withDensity_indicator_one h]
  apply withDensity_congr_ae
  have a : ⇑f =ᵐ[D.μ x] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [a] with p hp
  by_cases m : p ∈ A <;> simp [weight,hp,m]

section
omit [CompleteSpace H]

omit [SecondCountableTopology X] [CompleteSpace X] in
private theorem char_add (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : StrongDual ℝ X) :
    charFunDual (μ + ν) L = charFunDual μ L + charFunDual ν L := by
  have h (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (e L) ρ :=
    (integrable_const (1:ℝ)).mono' (continuous_e L).aestronglyMeasurable
      (ae_of_all _ fun x => le_of_eq (unit L x))
  exact integral_add_measure (h _) (h _)

theorem parallelogram (x y : H) (s : Set X) :
    (D.μ (x+y)).real s + (D.μ (x-y)).real s = 2 * ((D.μ x).real s + (D.μ y).real s) := by
  have e : D.μ (x+y) + D.μ (x-y) = D.μ x + D.μ y + (D.μ x + D.μ y) := by
    apply Measure.ext_of_charFunDual
    funext L
    simp only [char_add,D.spectral,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right]
    ring
  have d := congrArg (fun ν : Measure X => ν.real s) e
  simp only [Measure.real_def, Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at d
  rw [two_mul]
  rw [ENNReal.toReal_add (a := D.μ x s + D.μ y s) (by finiteness) (by finiteness),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at d
  exact d

theorem scale (c : ℂ) (x : H) :
    D.μ (c • x) = ENNReal.ofReal (‖c‖^2) • D.μ x := by
  let : IsFiniteMeasure (ENNReal.ofReal (‖c‖^2) • D.μ x) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [D.spectral, map_smul, inner_smul_left, inner_smul_right, charFunDual_apply,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), ← charFunDual_apply, D.spectral,
    Complex.real_smul, ← mul_assoc, mul_comm (starRingEnd ℂ c), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

omit [SecondCountableTopology X] [CompleteSpace X] [BorelSpace X] in
theorem null_iff (x : H) (s : Set X) : (D.μ x).real s = 0 ↔ D.μ x s = 0 :=
  by simp [Measure.real_def,ENNReal.toReal_eq_zero_iff,measure_ne_top]

omit [SecondCountableTopology X] [CompleteSpace X] [BorelSpace X] in
theorem null_zero (s : Set X) : (D.μ 0).real s = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  exact (measureReal_mono (Set.subset_univ s)).trans (by rw [D.mass]; simp)

def nullSpace (s : Set X) : Submodule ℂ H where
  carrier := {x | (D.μ x).real s = 0}
  zero_mem' := D.null_zero s
  add_mem' {x y} hx hy := by
    change (D.μ x).real s = 0 at hx
    change (D.μ y).real s = 0 at hy
    change (D.μ (x+y)).real s = 0
    have a := D.parallelogram x y s
    linarith [show 0 ≤ (D.μ (x-y)).real s from measureReal_nonneg,
      show 0 ≤ (D.μ (x+y)).real s from measureReal_nonneg]
  smul_mem' c x hx := by
    rw [Set.mem_ofPred,D.null_iff,D.scale,Measure.smul_apply,(D.null_iff x s).mp hx,smul_zero]

theorem closed (s : Set X) : IsClosed (D.nullSpace s : Set H) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have p : (D.nullSpace s : Set H) ⊆ {y | (D.μ x).real s ≤ 2 * ‖x - y‖^2} := by
    intro y hy
    change (D.μ y).real s = 0 at hy
    change (D.μ x).real s ≤ _
    have a := D.parallelogram (x-y) y s
    rw [sub_add_cancel, hy, add_zero] at a
    have b := measureReal_mono (μ := D.μ (x-y)) (Set.subset_univ s)
    rw [D.mass] at b
    linarith [show 0 ≤ (D.μ (x-y-y)).real s from measureReal_nonneg]
  have t : (D.μ x).real s ≤ 2 * ‖x - x‖^2 :=
    closure_minimal p (isClosed_le continuous_const (by fun_prop)) hx
  exact le_antisymm (by simpa using t) measureReal_nonneg

end

/-- If the subspace missing a spectral set has to be trivial, all the
spectral measures agree about whether that set is null or conull. -/
theorem alternative (s : Set X) (hs : MeasurableSet s)
    (irr : D.nullSpace s = ⊥ ∨ D.nullSpace s = ⊤) :
    (∀ x, D.μ x s = 0) ∨ ∀ x, D.μ x sᶜ = 0 := by
  rcases irr with bot | top
  · right
    intro x
    obtain ⟨y,hy⟩ := D.restrict x hs.compl
    have h : y ∈ D.nullSpace s := by
      apply (D.null_iff y s).mpr
      rw [hy,Measure.restrict_apply hs,Set.inter_compl_self,measure_empty]
    rw [bot,Submodule.mem_bot] at h
    rw [← Measure.restrict_apply_univ,← hy,h]
    exact (D.null_iff _ _).mp (D.null_zero _)
  · left
    intro x
    exact (D.null_iff x s).mp (show x ∈ D.nullSpace s from top.symm ▸ Submodule.mem_top)

/-- A real invariant has one value shared by all states. -/
theorem sharp (f : X → ℝ) (hf : Measurable f)
    (irr : ∀ q : ℚ, D.nullSpace {p | f p < q} = ⊥ ∨ D.nullSpace {p | f p < q} = ⊤)
    (x₀ : H) (n : x₀ ≠ 0) :
    ∃ p₀, ∀ x, ∀ᵐ p ∂D.μ x, f p = f p₀ := by
  let s (q : ℚ) := {p | f p < q}
  let A (q : ℚ) := ∀ x, D.μ x (s q)ᶜ = 0
  have common (x : H) : ∀ᵐ p ∂D.μ x, ∀ q : ℚ, f p < q ↔ A q := by
    rw [ae_all_iff]
    intro q
    by_cases h : A q
    · filter_upwards [show ∀ᵐ p ∂D.μ x, p ∈ s q from ae_iff.mpr (h x)] with p hp
      exact iff_of_true hp h
    · have t := (D.alternative (s q) (measurableSet_lt hf measurable_const) (irr q)).resolve_right h
      filter_upwards [show ∀ᵐ p ∂D.μ x, p ∉ s q by simpa [ae_iff] using t x] with p hp
      exact iff_of_false hp h
  have : NeZero (D.μ x₀) := ⟨fun z => by
    have h := D.mass x₀
    rw [z] at h
    exact n (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using h.symm)))⟩
  obtain ⟨p₀,h₀⟩ := (common x₀).exists
  refine ⟨p₀,fun x => ?_⟩
  filter_upwards [common x] with p h
  rcases lt_trichotomy (f p) (f p₀) with l|e|g
  · obtain ⟨q,u,v⟩ := exists_rat_btwn l
    exact False.elim (v.not_ge ((h₀ q).mpr ((h q).mp u)).le)
  · exact e
  · obtain ⟨q,u,v⟩ := exists_rat_btwn g
    exact False.elim (v.not_ge ((h q).mpr ((h₀ q).mp u)).le)

end Data

end
end FromAxioms.TranslationSpectrum
