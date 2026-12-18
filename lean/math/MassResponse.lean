import math.IsolatedMass

/-!
# Detecting a mass atom without a gap

Approach the real axis vertically. Multiplication by the imaginary
displacement bounds the scalar resolvent integrand by one and kills
all contributions except the atom. This limit does not assert an
analytic continuation through nearby spectral weight.
-/
namespace Theory.IsolatedMass
noncomputable section
open MeasureTheory Filter Set Topology

def vertical (ρ : Measure ℝ) (s ε : ℝ) :=
  (ε : ℂ) * Complex.I * propagator ρ (s + (ε : ℂ) * Complex.I)

private theorem bound (s t : ℝ) {ε : ℝ} (h : 0 < ε) :
    ‖(ε : ℂ) * Complex.I * ((s : ℂ) + ε * Complex.I - t)⁻¹‖ ≤ 1 := by
  have b := Complex.abs_im_le_norm ((s : ℂ) + ε * Complex.I - t)
  simp [abs_of_pos h] at b
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h,norm_inv,← div_eq_mul_inv]
  exact (div_le_one (h.trans_le b)).mpr b

theorem vertical_limit (ρ : Measure ℝ) [IsFiniteMeasure ρ] (s : ℝ) :
    Tendsto (vertical ρ s) (𝓝[>] 0) (𝓝 (ρ.real {s} : ℂ)) := by
  have a : (∫ t : ℝ, ({s} : Set ℝ).indicator (fun _ => (1:ℂ)) t ∂ρ) =
      (ρ.real {s} : ℂ) := by
    rw [integral_indicator (measurableSet_singleton s),integral_singleton,
      Complex.real_smul,mul_one]
  rw [← a]
  unfold vertical propagator
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε h
    exact ae_of_all _ (fun t => bound s t h)
  · filter_upwards with t
    by_cases e : t = s
    · subst t
      rw [indicator_of_mem (mem_singleton s)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε h
      have he : 0 < ε := h
      rw [add_sub_cancel_left,mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne')
        Complex.I_ne_zero)]
    · rw [indicator_of_notMem (show t ∉ ({s} : Set ℝ) from e)]
      have hz : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using hz.mul ((((hz.const_add (s:ℂ)).sub_const (t:ℂ))).inv₀
        (by rw [add_zero,← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm e))))

end
end Theory.IsolatedMass
