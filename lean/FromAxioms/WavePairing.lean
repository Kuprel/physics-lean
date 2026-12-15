import FromAxioms.ContinuumWave
import FromAxioms.WeakWaves

/-!
# Agreement of the two continuum constructions

The distribution of a mass-shell packet with integrable amplitude is
the integral of its classical wave against the test function. This checks
both the sign of the energy and the Fourier normalization.
-/

namespace FromAxioms.WavePairing

open MeasureTheory Wigner ParticleWaves ShellDecay QuantumField FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem kernel (q : Shell m) (φ : 𝓢(E, ℂ)) :
    𝓕 φ (freq q) = ∫ x : E, plane q x.ofLp • φ x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  have he : -2 * Real.pi * ⟪x, freq q⟫ =
      q.momentum 1 * x 1 + q.momentum 2 * x 2 + q.momentum 3 * x 3 - q.momentum 0 * x 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_four, freq]
    field_simp
    ring
  rw [he]
  rfl

theorem jointly_continuous :
    Continuous (fun z : E × Shell m => plane z.2 z.1.ofLp) := by
  have h (i) := (@ContinuumWave.momentum m i).comp (continuous_snd (X := E))
  have k (i) := (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
    (continuous_fst (Y := Shell m))
  unfold plane shellWave phase
  fun_prop

variable [SFinite μ]

theorem consistent (h : Integrable weight μ) (a : Lp V 2 μ)
    {u : Shell m → V} (ha : ⇑a =ᵐ[μ] u) (hu : Integrable u μ) (φ : 𝓢(E, ℂ)) :
    WeakWaves.wave h a φ = ∫ x : E, φ x • ContinuumWave.field μ u x.ofLp := by
  have hf : Integrable (fun z : E × Shell m => φ z.1 • (plane z.2 z.1.ofLp • u z.2))
      (volume.prod μ) := by
    refine (φ.integrable.norm.mul_prod hu.norm).mono' ?_ ?_
    · exact φ.continuous.aestronglyMeasurable.comp_fst.smul
        (jointly_continuous.aestronglyMeasurable.smul hu.1.comp_snd)
    · filter_upwards with z
      simp [norm_smul, plane, shellWave, norm_phase]
  rw [WeakWaves.value]
  simp_rw [ContinuumWave.field, ← integral_smul]
  rw [integral_integral_swap (f := fun x q => φ x • (plane q x.ofLp • u q)) hf]
  apply integral_congr_ae
  filter_upwards [ha] with q hq
  rw [hq, kernel, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm, smul_smul]

/-- Continuous compactly supported data give the same solution by both routes. -/
theorem regular (h : Integrable weight μ) {u : Shell m → V} (hu : ContinuumWave.Regular u) :
    ∃ a : Lp V 2 μ, ⇑a =ᵐ[μ] u ∧ KG m (ContinuumWave.field μ u) ∧
      ∀ φ : 𝓢(E, ℂ), WeakWaves.wave h a φ = ∫ x : E, φ x • ContinuumWave.field μ u x.ofLp := by
  let _ := compact_finite h
  have h₂ : MemLp u 2 μ := hu.cont.memLp_of_hasCompactSupport hu.support
  exact ⟨h₂.toLp u, h₂.coeFn_toLp, ContinuumWave.kg μ hu,
    consistent h _ h₂.coeFn_toLp (hu.cont.integrable_of_hasCompactSupport hu.support)⟩

end
end FromAxioms.WavePairing
