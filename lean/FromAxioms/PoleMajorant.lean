import FromAxioms.EnergySlice

/-!
# Uniform control of the Feynman prescription

Translating the Fourier transform's input changes only a phase. This
avoids a logarithmic loss from estimating the absolute value of a pole
before pairing with a test function.
-/
namespace FromAxioms.PoleMajorant
noncomputable section
open Real MeasureTheory Filter Set CausalPole EnergySlice MomentumEndpoint FreePropagators
open TimeOrdered (shift flip)
open scoped FourierTransform SchwartzMap

def freq : Test →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℂ ℂ 1 volume).comp (SchwartzMap.fourierTransformCLM ℂ)

def control : Seminorm ℂ Test :=
  (normSeminorm ℂ _).comp freq.toLinearMap +
    (normSeminorm ℂ _).comp (freq.comp flip).toLinearMap

theorem control_continuous : Continuous control :=
  freq.continuous.norm.add (freq.comp flip).continuous.norm

theorem shifted (f : Test) (ω t : ℝ) :
    ‖𝓕 (shift ω f : ℝ → ℂ) t‖ = ‖𝓕 (f : ℝ → ℂ) t‖ := by
  rw [fourier_real_eq,fourier_real_eq,← Fourier.fourierIntegral_def,
      ← Fourier.fourierIntegral_def]
  have he : ⇑(shift ω f) = f ∘ fun x => x + -ω := by
    ext1 x
    simp [shift,sub_eq_add_neg]
  rw [he,Fourier.fourierIntegral_comp_add_right,Circle.norm_smul]

theorem pole_estimate {ε : ℝ} (he : 0 < ε) (f : Test) (ω : ℝ) :
    ‖∫ E, pole ε E * shift ω f E‖ ≤ ‖2 * (π : ℂ) * Complex.I‖ * ‖freq f‖ := by
  rw [pair _ he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change _ ≤ ‖(SchwartzMap.fourierTransformCLM ℂ f).toLp 1 volume‖
  rw [SchwartzMap.norm_toLp_one]
  refine (norm_integral_le_integral_norm _).trans ?_
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have hi : Integrable (fun t => ‖F t‖) volume := F.integrable.norm
  refine le_trans ?_ (integral_mono_measure (μ := half) (Measure.restrict_le_self)
    (ae_of_all _ fun t => norm_nonneg (F t)) hi)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,shifted,damping,Complex.norm_exp,Complex.ofReal_re]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [pi_pos]) he.le) (le_of_lt ht)

def regular (m ε : ℝ) (f : Joint) (k : Space) :=
  ∫ E, TimeOrdered.scalar (energy m k) ε E * f (k,E)

def shell (m : ℝ) (f : Joint) (k : Space) :=
  TimeOrdered.boundary (energy m k) (atK k f)

theorem estimate {ε : ℝ} (he : 0 < ε) (m : ℝ) (k : Space) (hk : k ≠ 0) (f : Joint) :
    ‖regular m ε f k‖ ≤ ‖k‖⁻¹ * (‖2 * (π : ℂ) * Complex.I‖ * control (atK k f)) := by
  let ω := energy m k
  let φ := atK k f
  have h₁ : (∫ E, pole ε (ω-E) * φ E) = ∫ E, pole ε E * shift ω (flip φ) E := by
    symm
    rw [← integral_sub_left_eq_self _ volume ω]
    apply integral_congr_ae
    filter_upwards with E
    change pole ε (ω-E) * φ (-(ω-E-ω)) = _
    rw [show -(ω-E-ω) = E by ring]
  have h₂ : (∫ E, pole ε (ω+E) * φ E) = ∫ E, pole ε E * shift ω φ E := by
    symm
    rw [← integral_add_left_eq_self _ ω]
    apply integral_congr_ae
    filter_upwards with E
    change pole ε (ω+E) * φ (ω+E-ω) = _
    rw [add_sub_cancel_left]
  have ha : ‖k‖ ≤ ‖2 * TimeOrdered.z ω ε‖ := by
    have hb : ω ≤ ‖TimeOrdered.z ω ε‖ := by
      simpa [TimeOrdered.z] using Complex.re_le_norm (TimeOrdered.z ω ε)
    rw [norm_mul,Complex.norm_ofNat]
    linarith [show ‖k‖ ≤ ω from lower m k,norm_nonneg (TimeOrdered.z ω ε)]
  change ‖∫ E, TimeOrdered.scalar ω ε E * φ E‖ ≤ _
  rw [(TimeOrdered.pairing he ω φ).2,h₁,h₂,norm_mul,norm_inv]
  apply mul_le_mul (inv_anti₀ (norm_pos_iff.mpr hk) ha) _ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add (pole_estimate he (flip φ) ω)
    (pole_estimate he φ ω)).trans_eq ?_)
  rw [← mul_add,add_comm]
  rfl

theorem majorant :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Joint, ∀ m ε : ℝ, 0 < ε →
    ∀ᵐ k, ‖regular m ε f k‖ ≤ major k * (C * S.sup (schwartzSeminormFamily ℂ Mom ℂ) f) := by
  obtain ⟨S,C,hC,h⟩ := uniform control control_continuous
  refine ⟨S,‖2 * (π : ℂ) * Complex.I‖ * C,by positivity,fun f m ε he => ?_⟩
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with k hk
  refine (estimate he m k hk f).trans ?_
  unfold major
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h f k)
    (norm_nonneg (2 * (π : ℂ) * Complex.I))) (inv_nonneg.mpr (norm_nonneg k))).trans_eq (by ring)

end
end FromAxioms.PoleMajorant
