import Mathlib
import math.Irreducible

/-!
# The error in replacing the mean force by the force at the mean

Work in three dimensions, with the Euclidean operator norm for the
Hessian. Only the second derivative bound enters the final constant.
The potential itself may grow linearly.
-/
namespace Theory.ForceVariance
noncomputable section
open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace ContDiff


abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Packet := 𝓢(Space, ℂ)

structure Regular (V : Space → ℝ) (B L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  first : ∀ x, ‖fderiv ℝ V x‖ ≤ B
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ L

def force (V : Space → ℝ) (x : Space) := -gradient V x
def density (ψ : Packet) (x : Space) := ‖ψ x‖ ^ 2
def mean (ρ : Space → ℝ) (f : Space → Space) := ∫ x, ρ x • f x
def variance (ρ : Space → ℝ) := ∫ x, ρ x * ‖x - mean ρ id‖ ^ 2

variable {V : Space → ℝ} {B L : ℝ}

theorem Regular.diff (h : Regular V B L) : Differentiable ℝ V :=
  h.smooth.differentiable (by simp)

theorem Regular.growth (h : Regular V B L) (x : Space) :
    ‖V x‖ ≤ ‖V 0‖ + B * ‖x‖ := by
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.diff y) (fun y _ => h.first y) (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero] at he
  linarith [norm_le_norm_sub_add (V x) (V 0)]

theorem Regular.bounded (h : Regular V B L) (x : Space) : ‖force V x‖ ≤ B := by
  simpa [force, gradient] using h.first x

theorem Regular.continuous (h : Regular V B L) : Continuous (force V) :=
  ((InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (h.smooth.continuous_fderiv (by simp))).neg

theorem Regular.lipschitz (h : Regular V B L) (x y : Space) :
    ‖force V x - force V y‖ ≤ L * ‖x - y‖ := by
  have hd := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => h.second z) (Set.mem_univ y) (Set.mem_univ x)
  rw [force, force, neg_sub_neg, norm_sub_rev, gradient, gradient, ← map_sub,
    LinearIsometryEquiv.norm_map]
  exact he

theorem moments (ψ : Packet) (n : ℕ) : Integrable (fun x => ‖x‖^n * density ψ x) := by
  refine ((ψ.integrable_pow_mul volume n).mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)).mono'
    (by unfold density; fun_prop) ?_
  filter_upwards with x
  rw [density, Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℝ x) (by positivity)

theorem mass (ψ : Packet) : Integrable (density ψ) := by
  simpa only [pow_zero, one_mul] using moments ψ 0

theorem nonneg (ψ : Packet) (x : Space) : 0 ≤ density ψ x := sq_nonneg _

theorem location (ψ : Packet) : Integrable (fun x => density ψ x • x) := by
  apply (moments ψ 1).mono' (by unfold density; fun_prop)
  filter_upwards with x
  rw [norm_smul_of_nonneg (nonneg ψ x), pow_one, mul_comm]

theorem weighted (h : Regular V B L) (ψ : Packet) :
    Integrable (fun x => density ψ x • force V x) := by
  refine ((mass ψ).mul_const B).mono'
    ((mass ψ).aestronglyMeasurable.smul h.continuous.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul_of_nonneg (nonneg ψ x)]
  exact mul_le_mul_of_nonneg_left (h.bounded x) (nonneg ψ x)

theorem spread (ψ : Packet) (a : Space) :
    Integrable (fun x => density ψ x * ‖x-a‖^2) := by
  refine (((moments ψ 2).add ((mass ψ).mul_const (‖a‖^2))).const_mul 2).mono'
    (by unfold density; fun_prop) ?_
  filter_upwards with x
  have hx : ‖x-a‖^2 ≤ 2 * (‖x‖^2 + ‖a‖^2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖a‖), norm_sub_le x a, norm_nonneg (x-a)]
  have hp := nonneg ψ x
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left hx hp]

theorem mean_distance (ψ : Packet) (a : Space) :
    Integrable (fun x => density ψ x * ‖x-a‖) := by
  have h := ((location ψ).sub ((mass ψ).smul_const a)).norm
  simpa only [Pi.sub_apply, ← smul_sub, norm_smul_of_nonneg (nonneg ψ _)] using h

theorem rms (ψ : Packet) (hψ : ∫ x, density ψ x = 1) (a : Space) :
    (∫ x, density ψ x * ‖x-a‖) ≤ Real.sqrt (∫ x, density ψ x * ‖x-a‖^2) := by
  let m := ∫ x, density ψ x * ‖x-a‖
  have h : ∀ x, 2*m * (density ψ x * ‖x-a‖) ≤
      density ψ x * ‖x-a‖^2 + m^2 * density ψ x := by
    intro x
    nlinarith [mul_nonneg (nonneg ψ x) (sq_nonneg (‖x-a‖ - m))]
  have he := integral_mono ((mean_distance ψ a).const_mul (2*m))
    ((spread ψ a).add ((mass ψ).const_mul (m^2))) h
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add (spread ψ a) ((mass ψ).const_mul _),
    integral_const_mul, hψ] at he
  apply Real.le_sqrt_of_sq_le
  unfold m at he
  linarith

/-- The classical force is evaluated at the packet's mean position.
The bound uses total positional variance, including all three axes. -/
theorem estimate (h : Regular V B L) (ψ : Packet) (hψ : ∫ x, density ψ x = 1) :
    ‖mean (density ψ) (force V) - force V (mean (density ψ) id)‖ ≤
      L * Real.sqrt (variance (density ψ)) := by
  let a := mean (density ψ) id
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ (fderiv ℝ V) a)).trans (h.second a)
  have hf := weighted h ψ
  have hc := (mass ψ).smul_const (force V a)
  calc
    _ = ‖∫ x, (density ψ x • force V x - density ψ x • force V a)‖ := by
      rw [integral_sub hf hc, integral_smul_const, hψ, one_smul]
      rfl
    _ ≤ _ := (norm_integral_le_integral_norm _).trans (by
      refine (integral_mono (hf.sub hc).norm ((mean_distance ψ a).const_mul L) ?_).trans ?_
      · intro x
        simp only [Pi.sub_apply, ← smul_sub, norm_smul_of_nonneg (nonneg ψ x)]
        rw [mul_left_comm L]
        exact mul_le_mul_of_nonneg_left (h.lipschitz x a) (nonneg ψ x)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (rms ψ hψ a) hL)

end
end Theory.ForceVariance
