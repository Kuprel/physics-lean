import FromAxioms.CausalPole

/-!
# Time-ordered free propagator at fixed spatial momentum

For ω > 0 use z = ω − iε. One pole lies above and one below the real
energy axis. They give the two halves of exp(−i z |t|). The limit is
taken in the sense of tempered distributions in the energy variable.
-/
namespace FromAxioms.TimeOrdered
noncomputable section
open CausalPole MeasureTheory Filter Topology Set
open Complex (I)
open scoped SchwartzMap

def shift (ω : ℝ) : Test →L[ℂ] Test := SchwartzMap.compSubConstCLM ℂ ω
def flip : Test →L[ℂ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

theorem forward (ω : ℝ) (φ : Test) :
    Tendsto (fun ε => ∫ E, pole ε (ω - E) * φ E)
      (𝓝[>] (0 : ℝ)) (𝓝 (CausalPole.boundary (shift ω (flip φ)))) := by
  refine (CausalPole.limit (shift ω (flip φ))).congr' (Eventually.of_forall fun ε => ?_)
  rw [← integral_sub_left_eq_self _ volume ω]
  apply integral_congr_ae
  filter_upwards with E
  change pole ε (ω-E) * φ (-(ω-E-ω)) = _
  rw [show -(ω-E-ω) = E by ring]

theorem backward (ω : ℝ) (φ : Test) :
    Tendsto (fun ε => ∫ E, pole ε (ω + E) * φ E)
      (𝓝[>] (0 : ℝ)) (𝓝 (CausalPole.boundary (shift ω φ))) := by
  refine (CausalPole.limit (shift ω φ)).congr' (Eventually.of_forall fun ε => ?_)
  rw [← integral_add_left_eq_self _ ω]
  apply integral_congr_ae
  filter_upwards with E
  change pole ε (ω+E) * φ (ω+E-ω) = _
  rw [add_sub_cancel_left]

def z (ω ε : ℝ) := (ω : ℂ) - I * ε
def scalar (ω ε E : ℝ) := 1 / (z ω ε ^ 2 - (E : ℂ)^2)

theorem split {ε : ℝ} (he : 0 < ε) (ω E : ℝ) :
    scalar ω ε E = (2 * z ω ε)⁻¹ * (pole ε (ω-E) + pole ε (ω+E)) := by
  have h₀ : z ω ε ≠ 0 := nonzero he ω
  have h₁ : z ω ε - E ≠ 0 := by
    unfold z
    rw [sub_right_comm, ← Complex.ofReal_sub]
    exact nonzero he _
  have h₂ : z ω ε + E ≠ 0 := by
    unfold z
    rw [sub_add_eq_add_sub, ← Complex.ofReal_add]
    exact nonzero he _
  have h (E : ℝ) : pole ε (ω + E) = 1 / (z ω ε + E) := by
    rw [pole, z, Complex.ofReal_add, sub_add_eq_add_sub]
  rw [scalar, sq_sub_sq, sub_eq_add_neg ω E, h, h, Complex.ofReal_neg, ← sub_eq_add_neg]
  field_simp
  ring

def boundary (ω : ℝ) : Test →L[ℂ] ℂ :=
  (2 * (ω : ℂ))⁻¹ •
    (CausalPole.boundary.comp ((shift ω).comp flip) + CausalPole.boundary.comp (shift ω))

theorem pairing {ε : ℝ} (he : 0 < ε) (ω : ℝ) (φ : Test) :
    Integrable (fun E => scalar ω ε E * φ E) ∧
    (∫ E, scalar ω ε E * φ E) = (2 * z ω ε)⁻¹ *
      ((∫ E, pole ε (ω-E) * φ E) + ∫ E, pole ε (ω+E) * φ E) := by
  have h₁ : Integrable (fun E => pole ε (ω-E) * φ E) := by
    have h := (CausalPole.integrable (shift ω (flip φ)) he).comp_sub_left ω
    refine h.congr (ae_of_all _ fun E => ?_)
    change pole ε (ω-E) * φ (-(ω-E-ω)) = _
    rw [show -(ω-E-ω) = E by ring]
  have h₂ : Integrable (fun E => pole ε (ω+E) * φ E) := by
    have h := (CausalPole.integrable (shift ω φ) he).comp_add_left ω
    refine h.congr (ae_of_all _ fun E => ?_)
    change pole ε (ω+E) * φ (ω+E-ω) = _
    rw [add_sub_cancel_left]
  simp_rw [split he ω, mul_assoc, add_mul]
  exact ⟨(h₁.add h₂).const_mul _, by rw [integral_const_mul, integral_add h₁ h₂]⟩

theorem limit {ω : ℝ} (hw : 0 < ω) (φ : Test) :
    Tendsto (fun ε : ℝ => ∫ E, scalar ω ε E * φ E) (𝓝[>] 0) (𝓝 (boundary ω φ)) := by
  have hz : Tendsto (fun ε => (2 * z ω ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (2 * (ω : ℂ))⁻¹) := by
    have hn : (ω : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have h : ContinuousAt (fun ε => (2 * z ω ε)⁻¹) 0 := by
      apply ContinuousAt.inv₀ (by unfold z; fun_prop)
      simp [z, hn]
    simpa [z] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (hz.mul ((forward ω φ).add (backward ω φ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (pairing (show 0 < ε from he) ω φ).2.symm


def symbol (ω E : ℝ) := (ω : ℂ)^2 - (E : ℂ)^2

theorem symbol_growth (ω : ℝ) : (symbol ω).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const ((ω : ℂ)^2)).sub (Function.Complex.hasTemperateGrowth_ofReal.pow 2)

theorem neq {ε : ℝ} (he : 0 < ε) (ω E : ℝ) : z ω ε ^ 2 - (E : ℂ)^2 ≠ 0 := by
  rw [sq_sub_sq]
  apply mul_ne_zero
  · rw [z, sub_add_eq_add_sub, ← Complex.ofReal_add]
    exact nonzero he _
  · rw [z, sub_right_comm, ← Complex.ofReal_sub]
    exact nonzero he _

/-- Multiplication by the Klein–Gordon symbol gives the constant
distribution 1, the Fourier transform of a unit contact term. -/
theorem contact {ω : ℝ} (hw : 0 < ω) (φ : Test) :
    boundary ω (SchwartzMap.smulLeftCLM ℂ (symbol ω) φ) = ∫ E, φ E := by
  let c (ε : ℝ) := (ω : ℂ)^2 - z ω ε ^ 2
  have hc : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous c := by unfold c z; fun_prop
    simpa [c, z] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (hc.mul (limit hw φ)).const_add (∫ E, φ E)
  rw [zero_mul, add_zero] at h
  refine tendsto_nhds_unique (limit hw _) (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  have hi := (pairing hε ω φ).1
  rw [← integral_const_mul, ← integral_add φ.integrable (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with E
  rw [SchwartzMap.smulLeftCLM_apply_apply (symbol_growth ω), smul_eq_mul, scalar, symbol]
  have hn := neq hε ω E
  unfold c
  field_simp
  ring

theorem away {ω E : ℝ} (h : ω^2 - E^2 ≠ 0) :
    Tendsto (fun ε => scalar ω ε E) (𝓝[>] 0) (𝓝 ((1 / (ω^2 - E^2) : ℝ) : ℂ)) := by
  have hn : (ω : ℂ)^2 - (E : ℂ)^2 ≠ 0 := by exact_mod_cast h
  have hc : ContinuousAt (fun ε => scalar ω ε E) 0 := by
    unfold scalar z
    exact continuousAt_const.div (by fun_prop) (by simpa using hn)
  simpa [scalar, z] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- The two time directions use the same decaying factor. In the
Fourier convention of Mathlib the physical time on either branch is
2πt in magnitude. -/
theorem time_order {ε : ℝ} (he : 0 < ε) (ω E : ℝ) :
    scalar ω ε E = (2 * z ω ε)⁻¹ * (2 * (Real.pi : ℂ) * I) *
      ((∫ t, kernel ε (ω - E) t ∂half) + ∫ t, kernel ε (ω + E) t ∂half) := by
  rw [split he, transform he, transform he]
  ring

def branch (ω sign t : ℝ) :=
  I / (2 * (ω : ℂ)) * Complex.exp (-I * ω * sign * t)

/-- The two branches agree at coincident times. Their time derivatives
jump by one, fixing the sign of the delta function. -/
theorem jump {ω : ℝ} (hw : 0 < ω) :
    branch ω 1 0 = branch ω (-1) 0 ∧
    deriv (branch ω 1) 0 - deriv (branch ω (-1)) 0 = 1 := by
  have hω : (ω : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hd (s : ℝ) : deriv (branch ω s) 0 = (s : ℂ) / 2 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul
      (-I * ω * (s : ℂ))).cexp).const_mul (I / (2 * (ω : ℂ)))
    unfold branch
    rw [h.deriv]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero,
      one_mul, mul_one]
    field_simp
    linear_combination -(s : ℂ) * Complex.I_sq
  refine ⟨by simp [branch], ?_⟩
  rw [hd, hd]
  norm_num

end
end FromAxioms.TimeOrdered
