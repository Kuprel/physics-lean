import math.LLMForm
import math.LLMInterior

/-!
# The coupled scalar and one-form equations

Equations (2.7) and (2.12) of Lin–Lunin–Maldacena with ε₁₂ = 1.
Every derivative in the equations must exist. The result applies to
all integrable real boundary occupations. Smoothness of the resulting
ten-dimensional geometry across y = 0 is a separate question.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory

structure Equations (z V₁ V₂ : Profile ℝ) : Prop where
  scalar : Solves z
  first_y : ∀ a b y, 0 < y → DifferentiableAt ℝ (V₁ a b) y
  second_y : ∀ a b y, 0 < y → DifferentiableAt ℝ (V₂ a b) y
  first_b : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => V₁ a t y) b
  second_x : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => V₂ t b y) a
  rise₁ : ∀ a b y, 0 < y → y * dy V₁ a b y = db z a b y
  rise₂ : ∀ a b y, 0 < y → y * dy V₂ a b y = -dx z a b y
  curl : ∀ a b y, 0 < y → y * (dx V₂ a b y - db V₁ a b y) = dy z a b y

theorem integrated_lift (f : ℂ → ℝ) (a b y : ℝ) :
    y * integrate liftRate f a b y = integrate side f a b y := by
  simp only [integrate, smul_eq_mul]
  rw [mul_left_comm, ← integral_const_mul]
  simp only [entry, ← mul_assoc y, lift_side]

theorem integrated_swap (f : ℂ → ℝ) (a b y : ℝ) :
    y * integrate (swap liftRate) f a b y = integrate (swap side) f a b y := by
  simp only [integrate, smul_eq_mul]
  rw [mul_left_comm, ← integral_const_mul]
  simp only [entry, swap, ← mul_assoc y, lift_side]

theorem integrated_curl {f : ℂ → ℝ} (hf : Integrable f) (a b y : ℝ) (hy : 0 < y) :
    y * (integrate along f a b y + integrate (swap along) f a b y) =
      -integrate height f a b y := by
  rw [integrate, integrate, integrate, ← smul_add, ← integral_add
    (control_along.integrable hf a b hy) (control_along.swap.integrable hf a b hy)]
  simp only [smul_eq_mul]
  rw [mul_left_comm, ← integral_const_mul, ← mul_neg, ← integral_neg]
  simp only [entry, swap, ← add_mul, ← mul_assoc y, curl_rate _ _ hy, neg_mul]

theorem equations {f : ℂ → ℝ} (hf : Integrable f) :
    Equations (signed (surface f)) (first f) (second f) := by
  refine ⟨(solves hf).signed, fun a b y hy => (rise_first hf a b y hy).differentiableAt,
    fun a b y hy => (rise_second hf a b y hy).differentiableAt,
    fun a b y hy => (rate_first hf a b y hy).differentiableAt,
    fun a b y hy => (rate_second hf a b y hy).differentiableAt, ?_, ?_, ?_⟩
  · intro a b y hy
    rw [dy, (rise_first hf a b y hy).deriv, mul_neg, integrated_swap, db]
    simp only [signed, deriv_const_sub, (rate_b hf a b y hy).deriv]
  · intro a b y hy
    rw [dy, (rise_second hf a b y hy).deriv, integrated_lift, dx]
    simp only [signed, deriv_const_sub, (rate_x hf a b y hy).deriv, neg_neg]
  · intro a b y hy
    rw [dx, db, (rate_second hf a b y hy).deriv, (rate_first hf a b y hy).deriv,
      sub_neg_eq_add, integrated_curl hf a b y hy, dy]
    exact (congrArg Neg.neg (rate_y hf a b y hy).deriv).symm.trans
      (deriv_const_sub (f := surface f a b) _).symm

theorem disk_equations : Equations (signed (surface black)) (first black) (second black) :=
  equations black_integrable

theorem vacuum_equations {n : ℕ} (hn : n ≠ 0) :
    Equations (signed (surface (scaled n))) (first (scaled n)) (second (scaled n)) :=
  equations (scaled_integrable hn)

end
end Theory.Droplet
