import Mathlib
import math.Irreducible

/-!
# Stability from the fermionic kinetic and electrostatic bounds

A uniform charge bound is encoded in the constant A in the electrostatic
inequality. The attractive potential is at most A times the inverse
distance to a nearest nucleus. No separation of the nuclei is required.
-/
namespace Theory.CoulombStability
open Real MeasureTheory Set Metric
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)

def core (x : Space) : ℝ :=
  (ball (0:Space) 1).indicator (fun y => ‖y‖ ^ (-(5/2:ℝ))) x

theorem core_nonneg (x : Space) : 0 ≤ core x := by
  unfold core
  exact Set.indicator_nonneg (fun y _ => by positivity) x

theorem core_finite : Integrable core := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2)
    (by simp [Space]) (by norm_num [Space]) ?_ ?_
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),one_mul]
  · exact (by fun_prop : Measurable (fun y : Space => ‖y‖ ^ (-(5/2:ℝ)))).aestronglyMeasurable

def cost (C A : ℝ) := C * (A/C) ^ (5/2:ℝ)

theorem pointwise {C A u : ℝ} (hc : 0 < C) (ha : 0 ≤ A) (hu : 0 ≤ u) (x : Space) :
    (A/‖x‖)*u ≤ A*u + C*u^(5/3:ℝ) + cost C A * core x := by
  by_cases h : ‖x‖ < 1
  · have hq : Real.HolderConjugate (5/3) (5/2) := by rw [Real.holderConjugate_iff]; norm_num
    have hh := Real.young_inequality_of_nonneg hu
      (show 0 ≤ A/C * ‖x‖⁻¹ by positivity) hq
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _)] at hh
    rw [core,Set.indicator_of_mem (mem_ball_zero_iff.mpr h),cost]
    rw [show A/‖x‖*u = C*(u*(A/C * ‖x‖⁻¹)) by field_simp]
    have hp : 0 ≤ u^(5/3:ℝ) := by positivity
    have hr : 0 ≤ (A/C)^(5/2:ℝ) * ‖x‖^(-(5/2:ℝ)) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hh hc.le,mul_nonneg ha hu,
      mul_nonneg hc.le hp, mul_nonneg hc.le hr]
  · have hd := div_le_self ha (not_lt.mp h)
    have h₁ : 0 ≤ cost C A * core x :=
      mul_nonneg (by unfold cost; positivity) (core_nonneg _)
    exact (mul_le_mul_of_nonneg_right hd hu).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right h₁))

def allowance (C A : ℝ) := A + cost C A * (∫ x, core x)

/-- Given the kinetic and electrostatic inequalities, the same coefficient
works for every particle number, number of nuclei and nuclear geometry. -/
theorem stability {N M : ℕ} (R : Fin M → Space) {C A T U : ℝ} (hc : 0 < C) (ha : 0 ≤ A)
    (ρ V : Space → ℝ) (hr : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) (hp : Integrable fun x => ρ x ^ (5/3:ℝ))
    (hv : Integrable fun x => V x * ρ x)
    (mass : (∫ x, ρ x) = N)
    (kinetic : C * (∫ x, ρ x ^ (5/3:ℝ)) ≤ T)
    (electrostatic : -(∫ x, V x * ρ x) ≤ U)
    (near : ∀ᵐ x, V x ≤ A ∨ ∃ i, V x ≤ A/‖x - R i‖) :
    -allowance C A * ((N:ℝ) + M) ≤ T + U := by
  have hn : 0 ≤ cost C A := by unfold cost; positivity
  have hs (i : Fin M) (_ : i ∈ Finset.univ) : Integrable (fun x => core (x - R i)) :=
    core_finite.comp_sub_right _
  have ht := integrable_finsetSum Finset.univ hs
  have h₁ : (∫ x, V x * ρ x) ≤ ∫ x, A*ρ x+C*ρ x^(5/3:ℝ)+cost C A*(∑ i, core (x-R i)) := by
    apply integral_mono_ae hv (((hρ.const_mul A).add (hp.const_mul C)).add (ht.const_mul _))
    filter_upwards [near] with x hx
    have hx' := hr x
    rcases hx with h|⟨i,h⟩
    · exact (mul_le_mul_of_nonneg_right h hx').trans
        ((le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (mul_nonneg hn (Finset.sum_nonneg (fun j _ => core_nonneg _)))))
    · refine ((mul_le_mul_of_nonneg_right h hx').trans (pointwise hc ha hx' _)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => core (x-R i)) (fun _ _ => core_nonneg _)
          (Finset.mem_univ i)) hn)
  have hi : Integrable (fun x : Space => A*ρ x+C*ρ x^(5/3:ℝ)) :=
    (hρ.const_mul A).add (hp.const_mul C)
  rw [integral_add hi (ht.const_mul (cost C A)),
    integral_add (hρ.const_mul A) (hp.const_mul C),integral_const_mul,integral_const_mul,
    integral_const_mul,mass,integral_finsetSum _ hs] at h₁
  simp only [integral_sub_right_eq_self,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold allowance
  have hn' : 0 ≤ cost C A * (∫ x, core x) := mul_nonneg hn (integral_nonneg core_nonneg)
  linarith only [h₁,kinetic,electrostatic,mul_nonneg ha (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg hn' (Nat.cast_nonneg (α := ℝ) N)]

end
end Theory.CoulombStability
