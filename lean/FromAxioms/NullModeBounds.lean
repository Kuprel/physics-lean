import FromAxioms.NullSharpSymbol

/-!
# First moments and uniform bounds on a generator

A smooth profile with compact support away from zero has a Schwartz
current in affine distance. Its first absolute moment controls the
derivative of a dilation.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

theorem wave_cont (g : 𝓢(ℝ,ℂ)) : Continuous (wave g) := by
  rw [show wave g = fun u => 𝓕 (g : ℝ → ℂ) (factor*u) from funext (wave_fourier _),
    ← SchwartzMap.fourier_coe]
  exact (𝓕 g).continuous.comp (continuous_const.mul continuous_id')

theorem wave_first (g : 𝓢(ℝ,ℂ)) :
    Integrable (fun u => ‖u‖ * ‖wave g u‖) := by
  have i : Integrable (fun u : ℝ => ‖u‖ * ‖𝓕 (g : ℝ → ℂ) u‖) := by
    rw [← SchwartzMap.fourier_coe]
    have k := (𝓕 g).integrable_pow_mul (volume : Measure ℝ) 1
    simpa only [pow_one] using! k
  have j := (i.comp_mul_left' factor_pos.ne').const_mul (factor⁻¹)
  refine j.congr (ae_of_all _ fun u => ?_)
  change factor⁻¹ * (‖factor*u‖ * ‖𝓕 (g : ℝ → ℂ) (factor*u)‖) = ‖u‖ * ‖wave g u‖
  rw [wave_fourier,norm_mul,Real.norm_of_nonneg factor_pos.le,mul_assoc,
    inv_mul_cancel_left₀ factor_pos.ne']

namespace Mode
variable (v w : Mode) (ℏ : ℝ)

theorem current_cont : Continuous (v.current ℏ) :=
  continuous_const.mul (wave_cont (v.value_compact.toSchwartzMap v.value_smooth))

theorem current_first : Integrable (fun u => ‖u‖ * ‖v.current ℏ u‖) := by
  have h := (wave_first (v.value_compact.toSchwartzMap v.value_smooth)).const_mul
    ‖(κ ℏ:ℂ)/2‖
  refine h.congr (ae_of_all _ fun u => ?_)
  change ‖(κ ℏ:ℂ)/2‖ * (‖u‖ * ‖wave v.value u‖) = ‖u‖ * ‖v.current ℏ u‖
  rw [current,norm_mul,mul_left_comm]

theorem current_add (u : ℝ) :
    (v.add w).current ℏ u = v.current ℏ u + w.current ℏ u := by
  have a := (v.add w).potential_deriv ℏ u
  rw [funext (v.potential_add w ℏ)] at a
  exact a.unique ((v.potential_deriv ℏ u).add (w.potential_deriv ℏ u))

theorem current_times (c : ℂ) (u : ℝ) :
    (v.times c).current ℏ u = c * v.current ℏ u := by
  have a := (v.times c).potential_deriv ℏ u
  rw [funext (v.potential_times c ℏ)] at a
  exact a.unique ((v.potential_deriv ℏ u).const_mul c)

theorem uniform :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ u, ‖v.potential ℏ u‖ ≤ L) ∧ (∀ u, ‖v.current ℏ u‖ ≤ L) := by
  let a := ‖I * κ ℏ‖ * ∫ s, ‖v.amplitude s‖
  let b := ‖(κ ℏ:ℂ)/2‖ * ∫ p, ‖v.value p‖
  refine ⟨max 1 (max a b),le_max_left _ _,?_,?_⟩
  · intro u
    apply le_trans _ ((le_max_left a b).trans (le_max_right _ _))
    rw [potential,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,unit_norm,one_mul])
  intro u
  apply le_trans _ ((le_max_right a b).trans (le_max_right _ _))
  rw [current,wave,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul,unit_norm,one_mul])

end Mode

end
end FromAxioms.NullStress
