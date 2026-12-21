import math.ChargeAverage

/-!
# Norm of the weighted time average of a state

The input is a finite spectral measure and the two-time inner
product identity. No form of the spectral theorem for unbounded
operators is needed here.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

variable {a b m E R : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {u : ℝ → H}

def average (u : ℝ → H) (a R : ℝ) :=
  ∫ x in circle, (weight a R x : ℂ) • u (R*sin x)

theorem pair (c : Continuous u) (a R : ℝ) (v : H) :
    ⟪v,average u a R⟫_ℂ =
      ∫ x in circle, (weight a R x : ℂ) * ⟪v,u (R*sin x)⟫_ℂ := by
  have h : Continuous (fun x => (weight a R x : ℂ) • u (R*sin x)) := by
    unfold weight
    fun_prop
  rw [average,circle,← integral_inner (𝕜 := ℂ) h.integrableOn_Ioc]
  simp_rw [inner_smul_right]

theorem pair_left (c : Continuous u) (a R : ℝ) (v : H) :
    ⟪average u a R,v⟫_ℂ =
      ∫ x in circle, (weight a R x : ℂ) * ⟪u (R*sin x),v⟫_ℂ := by
  rw [← inner_conj_symm,pair c,← integral_conj]
  simp_rw [map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem pair_mode (c : Continuous u)
    (k : ∀ s t, ⟪u s,u t⟫_ℂ = charFun ν (t-s)) (a R s : ℝ) :
    ⟪average u a R,u s⟫_ℂ = ∫ E, mode s E * conj (amplitude a E R) ∂ν := by
  have l (t : ℝ) : ⟪u s,u t⟫_ℂ = ∫ E, mode t E * conj (mode s E) ∂ν := by
    rw [k,charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with E
    rw [← mode_sub,mode,Complex.ofReal_mul]
  have j : Measurable (fun E => conj (mode s E)) := by unfold mode; fun_prop
  have h (E : ℝ) : ‖conj (mode s E)‖ ≤ 1 := by simp [mode_norm]
  rw [← inner_conj_symm,pair c]
  simp_rw [l]
  rw [swap j h,← integral_conj]
  simp_rw [map_mul,starRingEnd_self_apply,mul_comm (conj _)]

theorem norm_average_sq (c : Continuous u)
    (k : ∀ s t, ⟪u s,u t⟫_ℂ = charFun ν (t-s)) (a R : ℝ) :
    ‖average u a R‖^2 = ∫ E, ‖amplitude a E R‖^2 ∂ν := by
  have j : Measurable (fun E => conj (amplitude a E R)) :=
    Complex.continuous_conj.measurable.comp (amplitude_measurable a R)
  have h (E : ℝ) : ‖conj (amplitude a E R)‖ ≤ normalization a R := by
    simpa using amplitude_le a E R
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← show ⟪average u a R,average u a R⟫_ℂ = (‖average u a R‖:ℂ)^2 from inner_self_eq_norm_sq_to_K _,pair c]
  simp_rw [pair_mode c k]
  rw [swap j h,← integral_complex_ofReal]
  simp_rw [Complex.mul_conj',Complex.ofReal_pow]

theorem norm_average (c : Continuous u)
    (k : ∀ s t, ⟪u s,u t⟫_ℂ = charFun ν (t-s))
    (p : 0 < a) (d : ∀ᵐ E ∂ν, a < E) (R : ℝ) :
    ‖average u a R‖ ≤ 2*π*‖u 0‖ := by
  have n : ‖u 0‖^2 = ν.real univ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← show ⟪u 0,u 0⟫_ℂ = (‖u 0‖:ℂ)^2 from inner_self_eq_norm_sq_to_K _,k,sub_self,charFun_zero]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_average_sq c k,mul_pow (2*π),n,mul_comm ((2*π)^2),← smul_eq_mul,
    ← integral_const]
  have j : Integrable (fun E => ‖amplitude a E R‖^2) ν := by
    refine (integrable_const ((2*π)^2)).mono'
      ((amplitude_measurable a R).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [d] with E h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    gcongr
    exact amplitude_bound p h R
  refine integral_mono_ae j (integrable_const _) ?_
  filter_upwards [d] with E h
  exact pow_le_pow_left₀ (norm_nonneg _) (amplitude_bound p h R) _

end
end Theory.ChargeDecay
