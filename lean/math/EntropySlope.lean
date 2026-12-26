import Mathlib
import math.Irreducible

/-!
# A one-sided entropy slope estimate

Consider a nonnegative entropy drop written as an integral of
nonnegative resolvent differences. A trial vector may touch the
optimum at zero and then cease to be optimal. Its pointwise
derivative gives a lower bound for the integrated slope. Truncating
each difference quotient at the trial derivative avoids any uniform
bound on the difference quotients near the spectral endpoints.
-/
namespace Theory.CutEntropy
open Filter Set Topology MeasureTheory
noncomputable section
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

theorem lower {d : ι → ℝ} {q : ℝ → ι → ℝ} {l : ℝ}
    (hd : Integrable d μ)
    (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (q t) μ)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ q t i)
    (trial : ∀ i, ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 (d i)) ∧
      ∀ᶠ t in 𝓝[>] 0, g t ≤ q t i)
    (h : Tendsto (fun t => ∫ i, q t i ∂μ) (𝓝[>] 0) (𝓝 l)) :
    (∫ i, d i ∂μ) ≤ l := by
  have lim (i) : Tendsto (fun t => (d ⊓ q t) i) (𝓝[>] 0) (𝓝 (d i)) := by
    obtain ⟨g,hg,le⟩ := trial i
    have e := (tendsto_const_nhds (x:=d i)).min hg
    rw [min_self] at e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' e tendsto_const_nhds
      (le.mono fun t ht => min_le_min_left _ ht) (Eventually.of_forall fun _ => min_le_left _ _)
  have hf : Tendsto (fun t => ∫ i, (d ⊓ q t) i ∂μ) (𝓝[>] 0) (𝓝 (∫ i, d i ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun i => ‖d i‖)
      (hi.mono fun t ht => (hd.inf ht).aestronglyMeasurable) _ hd.norm (ae_of_all _ lim)
    filter_upwards [hp] with t ht
    apply ae_of_all
    intro i
    change ‖min (d i) (q t i)‖ ≤ _
    rcases le_total (d i) (q t i) with h'|h'
    · rw [min_eq_left h']
    rw [min_eq_right h',Real.norm_of_nonneg (ht i),Real.norm_of_nonneg ((ht i).trans h')]
    exact h'
  exact le_of_tendsto_of_tendsto hf h (hi.mono fun t ht =>
    integral_mono (hd.inf ht) ht inf_le_right)

theorem slope {d : ι → ℝ} {Δ : ℝ → ι → ℝ} {f : ℝ → ℝ} {l : ℝ}
    (hd : Integrable d μ)
    (data : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (Δ t) μ ∧ (∀ i, 0 ≤ Δ t i) ∧
      (∫ i, Δ t i ∂μ) = f t - f 0)
    (trial : ∀ i, ∃ g : ℝ → ℝ, HasDerivAt g (d i) 0 ∧
      ∀ᶠ t in 𝓝[>] 0, g t - g 0 ≤ Δ t i)
    (h : HasDerivAt f l 0) : (∫ i, d i ∂μ) ≤ l := by
  refine lower (q:=fun t i => (t:ℝ)⁻¹*Δ t i) hd
    (data.mono fun t ht => ht.1.const_mul _) ?_ ?_ ?_
  · filter_upwards [data,self_mem_nhdsWithin] with t ht hpos i
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (ht.2.1 i)
  · intro i
    obtain ⟨g,dg,hg⟩ := trial i
    refine ⟨_,dg.tendsto_slope_zero_right,?_⟩
    filter_upwards [hg,self_mem_nhdsWithin] with t ht hpos
    rw [zero_add,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (le_of_lt hpos))
  refine h.tendsto_slope_zero_right.congr' ?_
  filter_upwards [data] with t ht
  rw [zero_add,smul_eq_mul,integral_const_mul,ht.2.2]
end
end Theory.CutEntropy
