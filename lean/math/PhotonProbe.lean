import math.PhotonLaunch
import math.PhotonExcitation

/-!
# A real test that sees an entire bounded momentum range

Choose a smooth frequency cutoff, pull its inverse transform back to
spacetime and add the adjoint pulse. The adjoint lives on the opposite
sheet. The chosen helicity therefore has no cancellation.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame FourierTransform DiagonalPulse
open scoped SchwartzMap ComplexConjugate

theorem cutoff (R : ℝ) : ∃ f : 𝓢(Four, ℂ), ∀ q : Four, ‖q‖ ≤ R → symbol f q = 1 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Four) R).exists_bound_of_continuousOn
    frequency_continuous.continuousOn
  let b : ContDiffBump (0 : Space) := ⟨|B|+1,|B|+2,by positivity,by linarith⟩
  have c : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  let g : 𝓢(Space, ℂ) := c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinate.symm (𝓕⁻ g)
  have e : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinate f = 𝓕⁻ g := by
    ext x
    change (𝓕⁻ g) (coordinate.symm (coordinate x)) = _
    rw [coordinate.symm_apply_apply]
  refine ⟨f,fun q hq => ?_⟩
  change (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ coordinate f)) (frequency q) = 1
  rw [e,fourier_fourierInv_eq]
  have h : ‖frequency q‖ ≤ B := hB q (by simpa [Metric.mem_closedBall] using hq)
  have a : frequency q ∈ Metric.closedBall (0 : Space) b.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖frequency q‖ ≤ |B|+1
    linarith [le_abs_self B]
  change (b (frequency q) : ℂ) = 1
  rw [b.one_of_mem_closedBall a,Complex.ofReal_one]

def realPulse (f : 𝓢(Four, ℂ)) : realTests := by
  let u := pulse true f
  refine ⟨u + adjointTest u,?_⟩
  change adjointTest (u + adjointTest u) = _
  rw [adjoint_sum,adjoint_involutive u,add_comm]

theorem pulse_amplitude (f : 𝓢(Four, ℂ)) (p : Point) :
    amplitude (realPulse f) true 1 p = symbol f (cone p) * gain p := by
  change amplitude (pulse true f + adjointTest (pulse true f)) true 1 p = _
  rw [amplitude_sum,amplitude_adjoint,pulse_off,map_zero,add_zero,pulse_on,symbol_integral]
  simp [response,phase,character,cone]

theorem pulse_visible {f : 𝓢(Four, ℂ)} {p : Point} (hp : p ∈ chart)
    (h : symbol f (cone p) ≠ 0) : amplitude (realPulse f) true 1 p ≠ 0 := by
  have a : 0 < p.1.1 := hp.1.1
  rw [pulse_amplitude]
  exact mul_ne_zero h (pow_ne_zero _ (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.ofReal_ne_zero.mpr (by positivity))))

end
end Theory.MaxwellReadings.Radiation
