import math.BinCounts

/-!
# Positive counts and shell calibration

The raw detector supplies nonnegative numbers on mass bins. Refinement
and exhaustion construct a measure. A second detector reports counts
between the smallest and largest gains in a bin. We recover its density
by comparing rational thresholds on finite-measure sets.
-/
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MassBins
variable {N : Set ℝ → ℝ≥0∞}

/-- Comparison on bins separates unequal densities, even for an
unbounded gain or infinite total mass. -/
theorem compare {ρ : Measure ℝ} [SigmaFinite ρ] {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (test : ∀ (s : Set ℝ), MeasurableSet s → ∀ a b : ℝ≥0∞,
      (∀ x ∈ s, a ≤ f x) → (∀ x ∈ s, g x ≤ b) → a * ρ s ≤ b * ρ s) :
    f ≤ᵐ[ρ] g := by
  let q := fun a : ℚ => (Real.toNNReal a : ℝ≥0∞)
  have no (a b : ℚ) (n : ℕ) : ∀ᵐ x ∂ρ,
      q b < q a → ¬ (q a ≤ f x ∧ g x ≤ q b ∧ x ∈ spanningSets ρ n) := by
    by_cases lt : q b < q a
    · let s := {x | q a ≤ f x ∧ g x ≤ q b ∧ x ∈ spanningSets ρ n}
      have ms : MeasurableSet s := (measurableSet_le measurable_const hf).inter
        ((measurableSet_le hg measurable_const).inter (measurableSet_spanningSets ρ n))
      have fin : ρ s < ∞ :=
        (measure_mono (show s ⊆ spanningSets ρ n from fun _ h => h.2.2)).trans_lt
          (measure_spanningSets_lt_top ρ n)
      have zero : ρ s = 0 := by
        by_contra hz
        exact (ENNReal.mul_lt_mul_left hz fin.ne lt).not_ge
          (test s ms (q a) (q b) (fun _ h => h.1) (fun _ h => h.2.1))
      simp only [lt,true_implies,ae_iff,not_not]
      exact zero
    · simp [lt]
  have all : ∀ᵐ x ∂ρ, ∀ a b : ℚ, ∀ n : ℕ,
      q b < q a → ¬ (q a ≤ f x ∧ g x ≤ q b ∧ x ∈ spanningSets ρ n) := by
    exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr (no a b)
  filter_upwards [all] with x hx
  by_contra! bad
  obtain ⟨a,_,ga,af⟩ := ENNReal.lt_iff_exists_rat_btwn.mp bad
  obtain ⟨b,_,gb,ba⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ga
  obtain ⟨n,hn⟩ := (eventually_mem_spanningSets ρ x).exists
  exact hx a b n ba ⟨af.le,gb.le,hn⟩

/-- Constant lower and upper comparisons on each measurable bin.
No density, disintegration or two-point formula is part of this test. -/
structure Bracket (N : Set ℝ → ℝ≥0∞) (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) : Prop where
  lower : ∀ s, MeasurableSet s → ∀ a, (∀ x ∈ s, a ≤ f x) → a * N s ≤ ν s
  upper : ∀ s, MeasurableSet s → ∀ b, (∀ x ∈ s, f x ≤ b) → ν s ≤ b * N s

/-- Comparing each measurable bin with two constant bounds determines
the second measure. Only the counts on measurable sets matter. -/
theorem recover {ρ : Measure ℝ} [SigmaFinite ρ]
    (counts : ∀ s, MeasurableSet s → ρ s = N s) {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (h : Bracket N ν f) :
    ν = ρ.withDensity f := by
  have ac : ν ≪ ρ := by
    intro s hs
    let u := toMeasurable ρ s
    have m : MeasurableSet u := measurableSet_toMeasurable ρ s
    have z : N u = 0 := (counts u m).symm.trans ((measure_toMeasurable (μ := ρ) s).trans hs)
    refine nonpos_iff_eq_zero.mp ((measure_mono (subset_toMeasurable ρ s)).trans ?_)
    simpa [z] using h.upper u m ∞ (fun _ _ => le_top)
  let g := ν.rnDeriv ρ
  have hg : Measurable g := ν.measurable_rnDeriv ρ
  have l : f ≤ᵐ[ρ] g := by
    apply compare hf hg
    intro s hs a b lo hi
    calc
      _ = a * N s := by rw [← counts s hs]
      _ ≤ ν s := h.lower s hs a lo
      _ = ∫⁻ x in s, g x ∂ρ := (Measure.setLIntegral_rnDeriv ac s).symm
      _ ≤ ∫⁻ _ in s, b ∂ρ := setLIntegral_mono' hs hi
      _ = _ := setLIntegral_const s b
  have u : g ≤ᵐ[ρ] f := by
    apply compare hg hf
    intro s hs a b lo hi
    calc
      _ = ∫⁻ _ in s, a ∂ρ := (setLIntegral_const s a).symm
      _ ≤ ∫⁻ x in s, g x ∂ρ := setLIntegral_mono' hs lo
      _ = ν s := Measure.setLIntegral_rnDeriv ac s
      _ ≤ b * N s := h.upper s hs b hi
      _ = _ := by rw [← counts s hs]
  exact (Measure.withDensity_rnDeriv_eq ν ρ ac).symm.trans
    (withDensity_congr_ae (u.antisymm l))

theorem finite_on_compacts {ρ : Measure ℝ} (counts : ∀ s, MeasurableSet s → ρ s = N s)
    (finite : ∀ K, IsCompact K → N K < ∞) : IsFiniteMeasureOnCompacts ρ where
  lt_top_of_isCompact := by
    intro K h
    rw [counts K h.measurableSet]
    exact finite K h

theorem nonnegative_support {ρ : Measure ℝ} (counts : ∀ s, MeasurableSet s → ρ s = N s)
    (negative : N (Iio 0) = 0) : ∀ᵐ s ∂ρ, 0 ≤ s := by
  rw [ae_iff]
  simp only [not_le]
  exact (counts _ measurableSet_Iio).trans negative
end MassBins
end
end Theory
