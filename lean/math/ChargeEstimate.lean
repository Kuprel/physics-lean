import math.ChargeFilter

/-!
# Decay from a constant commutator on a time interval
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

theorem pair_difference (c : Continuous u) (a : ℝ) (l : 0 ≤ R) (v w : H) {z : ℂ}
    (h : ∀ s : ℝ, |s| ≤ R → z = ⟪u s,v⟫_ℂ - ⟪w,u s⟫_ℂ) :
    (normalization a R : ℂ) * z = ⟪average u a R,v⟫_ℂ - ⟪w,average u a R⟫_ℂ := by
  have i : IntegrableOn (fun x => (weight a R x : ℂ) * ⟪u (R*sin x),v⟫_ℂ) circle :=
    (show Continuous (fun x => (weight a R x : ℂ) * ⟪u (R*sin x),v⟫_ℂ) by
      unfold weight; fun_prop).integrableOn_Ioc
  have j : IntegrableOn (fun x => (weight a R x : ℂ) * ⟪w,u (R*sin x)⟫_ℂ) circle :=
    (show Continuous (fun x => (weight a R x : ℂ) * ⟪w,u (R*sin x)⟫_ℂ) by
      unfold weight; fun_prop).integrableOn_Ioc
  rw [pair_left c,pair c,← integral_sub i j,normalization,← integral_complex_ofReal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_sub,h (R*sin x) (by
    rw [abs_mul,abs_of_nonneg l]
    exact mul_le_of_le_one_right l (abs_sin_le_one x))]

theorem commutator (c : Continuous u)
    (k : ∀ s t, ⟪u s,u t⟫_ℂ = charFun ν (t-s))
    (p : 0 < a) (d : ∀ᵐ E ∂ν, a < E) (l : 0 ≤ R) (v w : H) {z : ℂ}
    (h : ∀ s : ℝ, |s| ≤ R → z = ⟪u s,v⟫_ℂ - ⟪w,u s⟫_ℂ) :
    normalization a R * ‖z‖ ≤ 2*π*‖u 0‖*(‖v‖+‖w‖) := by
  calc
    _ ≤ |normalization a R| * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ = ‖⟪average u a R,v⟫_ℂ - ⟪w,average u a R⟫_ℂ‖ := by
      rw [← pair_difference c a l v w h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖average u a R‖ * ‖v‖ + ‖w‖ * ‖average u a R‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ _ := by
      rw [mul_comm ‖w‖,← mul_add]
      exact mul_le_mul_of_nonneg_right (norm_average c k p d R) (by positivity)

end
end Theory.ChargeDecay
