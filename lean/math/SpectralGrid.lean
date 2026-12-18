import math.RuelleTranslation

/-!
# A finite character approximation to a translation orbit

Sample each spectral measure on its own support. The resulting finite
character sums have the norm of the original vector and converge strongly
for every translation. This allows Fourier filtering without assuming a
joint density or a countable set of spectral atoms.
-/
namespace Theory.Ruelle.Grid
open MeasureTheory Filter SpectralCharacters Set
open scoped Topology InnerProductSpace
noncomputable section

variable {μ : Measure Event} [IsFiniteMeasure μ]

def cell (μ : Measure Event) [IsFiniteMeasure μ] (g : SimpleFunc Event Event) (p : Event) :=
  indicatorConstLp 2 (g.measurableSet_preimage {p}) (measure_ne_top μ _) (1:ℂ)

def sample (μ : Measure Event) [IsFiniteMeasure μ] (g : SimpleFunc Event Event)
    (L : StrongDual ℝ Event) : Lp ℂ 2 μ :=
  ∑ p ∈ g.range, e L p • cell μ g p

theorem sample_ae (g : SimpleFunc Event Event) (L : StrongDual ℝ Event) :
    ⇑(sample μ g L) =ᵐ[μ] (fun x => e L (g x)) := by
  classical
  have h (p : Event) : ⇑(e L p • cell μ g p) =ᵐ[μ]
      (fun x => if g x = p then e L p else 0) := by
    have hc : ⇑(cell μ g p) =ᵐ[μ] (g ⁻¹' {p}).indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hc, Lp.coeFn_smul (e L p) (cell μ g p)] with x hx he
    by_cases hp : g x = p <;> simp [he,hx,hp]
  apply (Lp.coeFn_finsetSum g.range (fun p => e L p • cell μ g p)).trans
  filter_upwards [(eventually_all_finset g.range).mpr (fun p _ => h p)]
    with x hx
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (g x) (g.mem_range_self x)]
  · simpa using hx (g x) (g.mem_range_self x)
  · intro p hp hn
    simpa [Ne.symm hn] using hx p hp

theorem sample_norm (g : SimpleFunc Event Event) (L : StrongDual ℝ Event) :
    ‖sample μ g L‖ = ‖vec μ L‖ := by
  apply le_antisymm
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [sample_ae (μ := μ) g L, vec_ae (μ := μ) L] with x hx hy
    simp [hx,hy,SpectralCharacters.unit]
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [sample_ae (μ := μ) g L, vec_ae (μ := μ) L] with x hx hy
    simp [hx,hy,SpectralCharacters.unit]

omit [IsFiniteMeasure μ] in
theorem norm_square (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · exact integral_congr_ae (ae_of_all _ (fun _ => inner_self_eq_norm_sq _))
  · exact L2.integrable_inner f f

theorem approx (g : ℕ → SimpleFunc Event Event) (h : ∀ᵐ p ∂μ,
    Tendsto (fun n => g n p) atTop (𝓝 p)) (L : StrongDual ℝ Event) :
    Tendsto (fun n => sample μ (g n) L) atTop (𝓝 (vec μ L)) := by
  have ht : Tendsto (fun n => ‖sample μ (g n) L - vec μ L‖^2) atTop (𝓝 0) := by
    let f := fun n p => ‖e L (g n p) - e L p‖^2
    have eq (n) : ‖sample μ (g n) L - vec μ L‖^2 = ∫ p, f n p ∂μ := by
      rw [norm_square]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (sample μ (g n) L) (vec μ L), sample_ae (μ := μ) (g n) L,
        vec_ae (μ := μ) L] with p hp hx hy
      simp only [hp,Pi.sub_apply,hx,hy,f]
    simp_rw [eq]
    have hm n : AEStronglyMeasurable (f n) μ :=
      ((((continuous_e L).measurable.comp (g n).measurable).sub
        (continuous_e L).measurable).norm.pow_const 2).aestronglyMeasurable
    have hb n : ∀ᵐ p ∂μ, ‖f n p‖ ≤ 4 := by
      refine ae_of_all _ (fun p => ?_)
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hu := norm_sub_le (e L (g n p)) (e L p)
      rw [SpectralCharacters.unit, SpectralCharacters.unit] at hu
      nlinarith [norm_nonneg (e L (g n p) - e L p)]
    have hl : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 0) := by
      filter_upwards [h] with p hp
      simpa [Function.comp_def, f] using
        ((((continuous_e L).continuousAt.tendsto.comp hp).sub_const (e L p)).norm.pow 2)
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ)) hm
      (integrable_const _) hb hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using ht.sqrt

end
end Theory.Ruelle.Grid
