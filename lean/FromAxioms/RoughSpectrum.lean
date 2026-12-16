import FromAxioms.SpectralUniqueness

/-!
# A signal outside the finite-first-moment class

Give energy 2^n weight 2^(-n). The signal is finite. Its real part
attains a maximum at zero, but the difference quotients at π/2^n
stay away from zero. Thus even changing the spectral representation
cannot put the signal under the older differentiability hypothesis.
-/
namespace FromAxioms.RoughSpectrum
open MeasureTheory Filter Topology Complex SpectralUniqueness
noncomputable section

def level (n : ℕ) : ℝ := 2^n
def amp (p : ℝ) : ℂ := (p : ℂ)⁻¹

theorem pos (n : ℕ) : 0 < level n := by unfold level; positivity

theorem levels : Measurable level := measurable_of_countable _
theorem weights : Measurable amp := by unfold amp; fun_prop

def geometric : Spectrum where
  μ := Measure.count.map level
  support := (ae_map_iff (p := fun p : ℝ => 0 ≤ p) levels.aemeasurable
    (isClosed_le continuous_const continuous_id).measurableSet).mpr (ae_of_all _ fun n => (pos n).le)
  w := amp
  finite := by
    rw [integrable_map_measure weights.aestronglyMeasurable levels.aemeasurable,
      integrable_count_iff]
    simpa [amp,level,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow] using
      summable_geometric_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)

def signal (t : ℝ) := (value geometric t).re

def loss (t p : ℝ) := amp p - amp p * wave p t

theorem difference (t : ℝ) (n : ℕ) :
    (loss t (level n)).re ≤ signal 0 - signal t := by
  have i : Integrable (loss t) (Measure.count.map level) :=
    geometric.finite.sub (integrable geometric (x := t) (by simp [SpectralUniqueness.upper]))
  have eq : ∫ p, loss t p ∂(Measure.count.map level) =
      value geometric (0:ℝ) - value geometric t := by
    have hz : value geometric (0:ℝ) = ∫ p, amp p ∂(Measure.count.map level) := by
      simp [value,geometric,wave]
    rw [hz]
    exact integral_sub geometric.finite (integrable geometric (x := t) (by simp [SpectralUniqueness.upper]))
  have hi := (integrable_map_measure i.aestronglyMeasurable levels.aemeasurable).mp i
  rw [integral_map levels.aemeasurable i.aestronglyMeasurable] at eq
  rw [signal,signal,← Complex.sub_re,← eq]
  have h := integral_re hi
  simp only [Function.comp_def,RCLike.re_to_complex] at h
  rw [← h]
  have hi' : Integrable (fun n => (loss t (level n)).re) Measure.count := hi.re
  rw [integral_countable hi']
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  have hs := (integrable_count_iff.mp hi.re).of_norm
  refine hs.le_tsum n ?_
  intro m _
  change 0 ≤ (loss t (level m)).re
  have hp := pos m
  rw [loss,amp,← Complex.ofReal_inv,Complex.sub_re,ofReal_re,
    Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have hw := (Complex.re_le_norm (wave (level m) t)).trans (bound hp.le (by simp [SpectralUniqueness.upper]))
  nlinarith [inv_pos.mpr hp]

def sample (n : ℕ) := Real.pi / level n

theorem sample_pos (n : ℕ) : 0 < sample n := div_pos Real.pi_pos (pos n)

theorem approach : Tendsto sample atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun n => (sample_pos n).ne'⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul Real.pi
  unfold sample
  simpa [level,div_eq_mul_inv,inv_pow] using h

theorem peak (t : ℝ) : signal t ≤ signal 0 := by
  have h := difference t 0
  have b := (Complex.re_le_norm (wave 1 t)).trans
    (bound zero_le_one (by simp [SpectralUniqueness.upper]))
  simp [loss,level,amp] at h
  linarith

theorem slope (n : ℕ) :
    (sample n)⁻¹ * (signal (sample n) - signal 0) ≤ -(2 / Real.pi) := by
  have h := difference (sample n) n
  have hval : wave (level n) (sample n) = -1 := by
    have hp : ((level n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pos n).ne'
    rw [wave,sample,Complex.ofReal_div,← exp_pi_mul_I]
    congr 1
    field_simp
  rw [loss,hval,amp,← ofReal_inv,mul_neg_one,sub_neg_eq_add,add_re,ofReal_re] at h
  rw [← div_eq_inv_mul,div_le_iff₀ (sample_pos n)]
  have e : -(2 / Real.pi) * sample n = -((level n)⁻¹ + (level n)⁻¹) := by
    unfold sample
    have hp := Real.pi_pos
    have hn := pos n
    field_simp
    ring
  rw [e]
  linarith

theorem rough {d : ℝ} (h : HasDerivAt signal d 0) : False := by
  have hm : IsLocalMax signal 0 := Eventually.of_forall peak
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp h).comp approach
  have hl : d ≤ -(2 / Real.pi) := le_of_tendsto lim
    (Eventually.of_forall fun n => by simpa [smul_eq_mul] using slope n)
  rw [hm.hasDerivAt_eq_zero h] at hl
  exact (neg_neg_of_pos (div_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos)).not_ge hl

/-- The obstruction is intrinsic to the observed real signal. -/
theorem no_finite_moment (S : Spectrum) (same : ∀ t : ℝ, (value S t).re = signal t) :
    ¬Integrable (fun p => ‖S.w p‖ * |p|) S.μ := by
  intro hm
  have hd := differentiable S hm (x := (↑(0:ℝ) : ℂ))
    (by simp [SpectralUniqueness.upper])
  have ha : HasDerivAt (value S ∘ Complex.ofReal)
      ((∫ p, S.w p * (wave p 0 * (I*p)) ∂S.μ) * 1) (0:ℝ) := by
    rw [← ofReal_zero]
    exact hd.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp)
      (Eventually.of_forall fun t => by simp [SpectralUniqueness.upper])
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ha
  apply rough
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => (same t).symm)

theorem initial : value geometric (0:ℝ) = 2 := by
  have hi : Integrable amp (Measure.count.map level) := geometric.finite
  have hc := (integrable_map_measure hi.aestronglyMeasurable levels.aemeasurable).mp hi
  have h : value geometric (0:ℝ) = ∫ p, amp p ∂(Measure.count.map level) := by
    simp [value,geometric,wave]
  rw [h,integral_map levels.aemeasurable hi.aestronglyMeasurable]
  change ∫ n, (amp ∘ level) n ∂Measure.count = _
  rw [integral_countable hc]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    Function.comp_apply,amp,level,Complex.ofReal_pow,Complex.ofReal_ofNat,← inv_pow]
  rw [tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num

/-- The stronger uniqueness theorem guarantees a nonzero signal
somewhere in every open interval despite the divergent first moment. -/
theorem strict_extension :
    (¬Integrable (fun p => ‖geometric.w p‖ * |p|) geometric.μ) ∧
    ∀ a b : ℝ, a < b → ∃ t ∈ Set.Ioo a b, value geometric t ≠ 0 := by
  refine ⟨no_finite_moment geometric (fun _ => rfl),fun a b hab => ?_⟩
  by_contra! h
  exact (by norm_num : (2:ℂ) ≠ 0) (initial.symm.trans (unique geometric hab h 0))

end
end FromAxioms.RoughSpectrum
