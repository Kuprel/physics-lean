import FromAxioms.NullKernel

/-!
# Summability of the entropy kernel

Pair reflection interchanges the two auxiliary indices. This lets the
arithmetic mean bound use the ordinary trace of the auxiliary density
matrix, even if the trace of its square root is infinite.
-/
namespace FromAxioms.NullEntropy
open Set MeasureTheory Real
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} {K : ι → ℝ} {f : ι → ι → ℝ → ℝ → ℂ}
    {μ : Measure ℝ}

def weight (K : ι → ℝ) (i : ι) := exp (-2*π*K i)

def majorant (μ : Measure ℝ) (K : ι → ℝ) (f : ι → ι → ℝ → ℝ → ℂ) (p : ι × ι) :=
  weight K p.1 * amplitude μ (f p.1 p.2)^2

theorem coefficient (α x y : ℝ) :
    1/(2*π)*thermal α*(π^2*(α^2+1)*exp (-π*(x+y))) ≤ exp (-2*π*x) + exp (-2*π*y) := by
  have hh : exp (-π*(x+y)) ≤ exp (-2*π*x) + exp (-2*π*y) := by
    have hp := pi_pos
    rcases le_total x y with h|h
    · exact (exp_le_exp.mpr (by nlinarith only [h,hp])).trans (le_add_of_nonneg_right (exp_pos _).le)
    exact (exp_le_exp.mpr (by nlinarith only [h,hp])).trans (le_add_of_nonneg_left (exp_pos _).le)
  calc
    _ = (π/2)*(thermal α*(α^2+1))*exp (-π*(x+y)) := by field_simp
    _ ≤ (π/2)*(1/π)*exp (-π*(x+y)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (kernel_bound _) (by positivity)) (by positivity)
    _ ≤ exp (-π*(x+y)) := by rw [show π/2*(1/π)=1/2 by field_simp]; linarith [exp_pos (-π*(x+y))]
    _ ≤ _ := hh

theorem bounded_term [SFinite μ]
    (h : ∀ i j r θ, f j i r (-θ) = conj (f i j r θ)) (p : ι × ι) :
    ‖term μ K f p‖ ≤ majorant μ K f p + majorant μ K f p.swap := by
  obtain ⟨i,j⟩ := p
  have he : amplitude μ (f j i) = amplitude μ (f i j) := by
    simp only [amplitude,reflected (h i j),Complex.norm_conj]
  simp only [term,majorant,Prod.swap_prod_mk,square μ _ (h i j),he,weight,← add_mul]
  have ht := thermal_pos (K i-K j)
  have hsq := Complex.normSq_nonneg (∫ r, wave (K i-K j) (f i j) r ∂μ)
  rw [neg_mul,neg_mul,neg_mul,norm_neg,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (coefficient _ _ _) (phase_bound _ _ _) hsq (by positivity)

theorem summable_major (hz : Summable (weight K)) {b : ℝ}
    (hr : ∀ i, ∀ s : Finset ι, ∑ j ∈ s, amplitude μ (f i j)^2 ≤ b) :
    Summable (majorant μ K f) := by
  have hp (p : ι × ι) : 0 ≤ majorant μ K f p := by unfold majorant weight; positivity
  have le (i) (s : Finset ι) :
      ∑ j ∈ s, majorant μ K f (i,j) ≤ weight K i * b := by
    simp only [majorant,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i s) (exp_pos _).le
  have hs (i) : Summable (fun j => majorant μ K f (i,j)) :=
    summable_of_sum_le (fun j => hp _) (le i)
  exact (summable_prod_of_nonneg hp).mpr ⟨hs,(hz.mul_right b).of_nonneg_of_le
    (fun i => tsum_nonneg fun j => hp _) (fun i => (hs i).tsum_le_of_sum_le (le i))⟩

theorem summable_kernel [SFinite μ] (hz : Summable (weight K))
    (h : ∀ i j r θ, f j i r (-θ) = conj (f i j r θ)) {g : ℝ → ℝ}
    (hi : ∀ i j, Integrable (fun r => ‖mode (f i j) r‖) μ)
    (hg : Integrable g μ)
    (hb : ∀ i, ∀ s : Finset ι, ∀ᵐ r ∂μ, √(∑ j ∈ s, ‖mode (f i j) r‖^2) ≤ g r) :
    Summable (term μ K f) := by
  have hs := summable_major hz (fun i => row (hi i) hg (hb i))
  exact Summable.of_norm_bounded (hs.add hs.prod_symm) (bounded_term h)
end
end FromAxioms.NullEntropy
