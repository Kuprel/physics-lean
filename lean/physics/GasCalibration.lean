import math.GasCalibration
import math.PairFreezeOut
import math.GasLightSheet
import physics.Axioms

namespace Theory.GasCalibration
noncomputable section
open Set Filter Topology Real MeasureTheory

section Equilibrium
open BoltzmannCollision BoltzmannCurrent
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) (ν : Measure (Channel P))
  (p : P → Four) (β : ℝ)

open GasFlux GasLightSheet LightSheets Raychaudhuri

/-- For a finite stationary gas all the differentiation and finite
moment conditions follow. The last inequality compares the measured
density with the initial geometric contraction. -/
theorem controls [Finite P] [MeasurableSingletonClass P] [IsFiniteMeasure μ]
    {I : Type*} (s : I → Set ℝ) (spectrumBound : Axioms.A24 s) (i : I)
    (spec : levels p ⊆ s i) {m : ℝ} (hs : shell p m)
    (J V : ℝ → Screen) (G ℏ c b : ℝ) (hh : 0 < ℏ)
    (cap : ∀ q, β * p q 0 ≤ b)
    (cut : (1+b) * (∫ q, weight p q * gibbs p β q ∂μ) ≤ -expansion J V 0 / (4 * (G * ℏ))) :
    Controls μ p (fun _ => gibbs p β) J V G ℏ c := by
  obtain ⟨L,lower⟩ := spectrumBound i
  have floor : PremiseLinks.EnergyFloor (levels p) L := fun _ hx => lower (spec hx)
  refine ⟨?_,fun _ _ _ _ => Integrable.of_finite,?_,Integrable.of_finite,⟨b,?_,cut⟩⟩
  · intro t _
    refine ⟨Eventually.of_forall fun _ => Integrable.of_finite.aestronglyMeasurable,
      Integrable.of_finite,Integrable.of_finite.aestronglyMeasurable,
      univ,univ_mem,fun _ => 0,Integrable.of_finite,?_⟩
    filter_upwards with q r _
    exact ⟨exp_pos _,differentiableAt_const _,by simp [integrand]⟩
  · intro t _
    filter_upwards with q
    have hw := incoming floor hs q
    simp only [deriv_const',abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hw) (exp_pos _).le
  · filter_upwards with q
    exact ⟨exp_pos _,by simpa [gibbs] using cap q⟩
end Equilibrium
end
end Theory.GasCalibration
