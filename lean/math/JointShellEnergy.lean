import math.LaplaceUniqueness
import math.RadialShellBounds

/-!
# Laplace uniqueness in the energy coordinate

Pairs are ordered as mass and energy. Each even power of mass gives a
locally finite weighted energy measure. Its positive time readings
are enough to recover the measure, including every endpoint atom.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {Q R : Measure (ℝ × ℝ)} {n : ℕ} {A B : Set ℝ} {t L : ℝ}

structure Supported (Q : Measure (ℝ × ℝ)) : Prop where
  finite : IsFiniteMeasure Q
  cone : ∀ᵐ y ∂Q, 0 ≤ y.1 ∧ y.1 ≤ y.2

def coefficient (n : ℕ) (y : ℝ × ℝ) := y.1 ^ (2*n)

theorem coefficient_meas (n : ℕ) : Measurable (coefficient n) := by
  unfold coefficient
  fun_prop

theorem coefficient_pos (n : ℕ) (y : ℝ × ℝ) : 0 ≤ coefficient n y := by
  rw [coefficient,pow_mul]
  positivity

theorem Supported.finite_moment (a : Supported Q) (n : ℕ) (b : 0 < t) :
    Integrable (fun y => coefficient n y * exp (-t*y.2)) Q := by
  let := a.finite
  refine (integrable_const (((2*n).factorial:ℝ)/t^(2*n))).mono'
    (by unfold coefficient; fun_prop) ?_
  filter_upwards [a.cone] with y h
  have u := h.1.trans h.2
  rw [Real.norm_of_nonneg (mul_nonneg (coefficient_pos _ _) (exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 (2*n)) (exp_pos _).le).trans
  simpa only [sub_zero,neg_zero,zero_mul,exp_zero,mul_one] using RadialShell.damp (2*n) b u

def energies (Q : Measure (ℝ × ℝ)) (n : ℕ) :=
  (Q.withDensity fun y => ENNReal.ofReal (coefficient n y)).map Prod.snd

def mixed (Q : Measure (ℝ × ℝ)) (n : ℕ) (t : ℝ) :=
  ∫ y, coefficient n y * exp (-t*y.2) ∂Q

theorem Supported.represents (h : Supported Q) (n : ℕ) :
    LaplaceTests.Represents (mixed Q n) (energies Q n) := by
  have c := (coefficient_meas n).ennreal_ofReal
  have d : ∀ᵐ y ∂Q, ENNReal.ofReal (coefficient n y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_,fun t p => ?_,fun t _ => ?_⟩
  · apply (ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mpr
    exact (ae_withDensity_iff c).mpr (h.cone.mono fun _ b _ => b.1.trans b.2)
  · rw [energies,integrable_map_measure (by fun_prop) measurable_snd.aemeasurable,
      integrable_withDensity_iff_integrable_smul' c d]
    simpa only [Pi.smul_apply,Function.comp_def,ENNReal.toReal_ofReal (coefficient_pos _ _),
      smul_eq_mul] using h.finite_moment n p
  rw [energies,integral_map measurable_snd.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul c d]
  simp only [mixed,ENNReal.toReal_ofReal (coefficient_pos _ _),smul_eq_mul]

end
end Theory.JointShell
