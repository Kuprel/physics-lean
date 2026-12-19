import physics.Axioms
import math.WedgeReadings
import physics.ObserverReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation WeylVacuum
  MeasureTheory Axioms ExperimentalConditions
open scoped Real ComplexConjugate ComplexOrder

namespace WedgeReadings
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {read : (X → ℝ) → ℝ}

theorem measure_eq (test : ScalarIntensity μ read) (b : X ≃ₜ X)
    (same : ∀ f, Continuous f → HasCompactSupport f → read (f ∘ b) = read f) :
    Measure.map b μ = μ := by
  have : (Measure.map b μ).Regular := Measure.Regular.map (μ := μ) b
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let f := (fun r : NNReal => Real.sqrt (r : ℝ)) ∘ g
  have c : Continuous f := by unfold f; fun_prop
  have k : HasCompactSupport f := g.hasCompactSupport.comp_left (by simp)
  have h := same f c k
  rw [test.intensity _ (c.comp b.continuous) (k.comp_homeomorph b),test.intensity f c k] at h
  rw [integral_map b.continuous.measurable.aemeasurable (by fun_prop)]
  simpa only [f,Function.comp_apply,Real.sq_sqrt (NNReal.coe_nonneg _)] using h

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}

def spectrum (test : ScalarIntensity μ read) (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverReadings.windows μ) prep) : Spectrum where
  μ := μ
  forward := (ObserverReadings.support spectrumBound copies).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  tempered := test.budget
  invariant r := measure_eq test (changeFrame r) (test.boosted r)
  rotation := measure_eq test turn test.turned

variable (S : Spectrum)

theorem scalar_wedge_vacuum (test : ScalarIntensity μ read) (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverReadings.windows μ) prep) :
    ∃ P : Spectrum, P.μ = μ ∧ Nonempty (Realized P) := by
  let P := spectrum test spectrumBound copies
  obtain ⟨v⟩ := GaussianReadings.reconstruct (covariance P) (positive P)
  exact ⟨P,rfl,⟨{ E := v.E, state := ⟨v.Ω,v.W,v.unit,v.adj,v.law,v.gaussian,v.total⟩ }⟩⟩

theorem temperature (test : ScalarIntensity μ read) (spectrumBound : A24 s)
    (copies : A25 s vac (ObserverReadings.windows μ) prep)
    {c a ℏ k : ℝ} (hc : 0 < c) (ha : 0 < a) (hh : 0 < ℏ) (hk : 0 < k) :
    ∃ P : Spectrum, P.μ = μ ∧ ∃ V : Realized P,
    let T := ℏ*a/(2*π*c*k)
    0 < T ∧ BisognanoWichmann.Thermal V.state c a (ℏ/(k*T)) := by
  obtain ⟨P,h,⟨V⟩⟩ := scalar_wedge_vacuum test spectrumBound copies
  exact ⟨P,h,V,BisognanoWichmann.temperature V.state hc ha hh hk⟩
end WedgeReadings
end
end Theory
