import FromAxioms.QuantumField

/-!
# Distributional mass-shell restriction

The normal coordinate is s = E − √(m²+|p|²) after orienting the energy
of each external leg. A time window of half width 2πT gives a delta
sequence in this coordinate. Multiplying the window by −2πi s yields
exactly a difference of two translates, including at s = 0.
-/
namespace FromAxioms.MassShellKernel
open Filter Topology MeasureTheory FourierTransform QuantumField
noncomputable section

def gap (m p E : ℝ) := E - Real.sqrt (m^2 + p^2)

theorem mass_shell {m p E : ℝ} (hm : 0 < m) (he : 0 < E) :
    gap m p E = 0 ↔ E^2 - p^2 = m^2 := by
  have hs : 0 < m^2+p^2 := by positivity
  rw [gap,sub_eq_zero]
  constructor
  · rintro rfl
    rw [Real.sq_sqrt hs.le]
    ring
  · intro h
    rw [show m^2+p^2 = E^2 by linarith,Real.sqrt_sq he.le]

def wave (t s : ℝ) := phase (-2*Real.pi*t*s)
def kernel (T s : ℝ) := ∫ t in -T..T, wave t s

private theorem exchange {T : ℝ} (ht : 0 ≤ T) (f : SchwartzMap ℝ ℂ) :
    (∫ s, kernel T s * f s) = ∫ t in -T..T, (𝓕 f) t := by
  have le : -T ≤ T := by linarith
  have h : Integrable (Function.uncurry (fun s t => wave t s * f s))
      (volume.prod (volume.restrict (Set.Ioc (-T) T))) := by
    apply (f.integrable.comp_fst _).mono
    · exact (show Continuous (fun z : ℝ × ℝ => wave z.2 z.1 * f z.1) by
        unfold wave phase
        fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by simp [Function.uncurry,wave,norm_phase]
  simp_rw [kernel,← intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le le]
  rw [integral_integral_swap h]
  congr 1
  funext t
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext s
  simp [wave,phase,mul_assoc,mul_comm s t]

theorem delta (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun T => ∫ s, kernel T s * f s) atTop (𝓝 (f 0)) := by
  have v : (∫ t, (𝓕 f) t) = f 0 := by
    have hv := congrArg (fun g : SchwartzMap ℝ ℂ => g 0) (fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) f)
    change (𝓕⁻ (𝓕 f)) 0 = f 0 at hv
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at hv
    simpa using hv
  have h := intervalIntegral_tendsto_integral (μ := volume) (𝓕 f).integrable
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  rw [v] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun T ht => (exchange ht f).symm)

open Complex in
theorem endpoints (T s : ℝ) :
    -2*Real.pi*I*s*kernel T s = wave T s - wave (-T) s := by
  let c := -2*(Real.pi:ℂ)*I*s
  have der (t : ℝ) : HasDerivAt (fun x => wave x s) (c*wave t s) t := by
    convert phase_derivative (((hasDerivAt_id' t).const_mul (-2*Real.pi)).mul_const s)
      using 1 <;> try rfl
    simp [c,wave,phase_ne_zero]
    ring
  have cont : Continuous (fun t => c*wave t s) := by unfold wave phase; fun_prop
  rw [kernel,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    (cont.intervalIntegrable _ _)

end
end FromAxioms.MassShellKernel
