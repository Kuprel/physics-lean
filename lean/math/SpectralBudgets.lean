import math.ObserverSpectrum

/-!
# A positive spectral weight controls every compact frequency bin

An inverse polynomial in the magnitude of the energy never vanishes.
This matters before the forward-cone theorem is available. After that
theorem the measured growth condition takes the usual signed form.
-/
namespace Theory.SpectralBudgets
open MeasureTheory LorentzSpectrum SpectralBoost ObserverSpectrum
noncomputable section

/-- The minimum of a positive continuous weight on a nonempty compact
set gives a uniform lower bound on the mass detected there. -/
theorem locally_finite {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (pos : ∀ x, 0 < w x) (cont : Continuous w)
    (h : Integrable w μ) : IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hk
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨q, _, hq⟩ := hk.exists_isMinOn ne cont.continuousOn
  exact lt_of_le_of_lt (measure_mono (fun r hr => hq hr)) (h.measure_ge_lt_top (pos q))

def Growth (μ : Measure Four) : Prop :=
  ∃ d : ℕ, Integrable (fun p => ((1 + |energy p.1|)^d)⁻¹) μ

variable {μ : Measure Four}

theorem finite (h : Growth μ) : IsFiniteMeasureOnCompacts μ := by
  obtain ⟨d,hd⟩ := h
  refine locally_finite (fun p => ?_) ?_ hd
  · positivity
  · unfold energy
    exact Continuous.inv₀ (by fun_prop) (fun p => by positivity)

theorem agree (h : ∀ᵐ p ∂μ, forward p) (d : ℕ) :
    (fun p : Four => ((1 + |energy p.1|)^d)⁻¹) =ᵐ[μ]
      (fun p : Four => ((1 + energy p.1)^d)⁻¹) := by
  filter_upwards [h] with p hp
  rw [abs_of_nonneg (show 0 ≤ energy p.1 from add_nonneg hp.1 hp.2.1)]

/-- With nonnegative observer windows, this single condition is
equivalent to the two earlier analytic hypotheses together. -/
theorem growth_iff (floor : floorTest μ) :
    Growth μ ↔ IsFiniteMeasureOnCompacts μ ∧
      ∃ d : ℕ, Integrable (fun p => ((1 + energy p.1)^d)⁻¹) μ := by
  constructor
  · intro h
    letI := finite h
    obtain ⟨d,hd⟩ := h
    exact ⟨inferInstance,d,hd.congr (agree (support μ floor) d)⟩
  · rintro ⟨h,d,hd⟩
    letI := h
    exact ⟨d,hd.congr (agree (support μ floor) d).symm⟩

end
end Theory.SpectralBudgets
