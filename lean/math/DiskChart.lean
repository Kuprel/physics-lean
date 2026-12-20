import math.DropletKernel
import Mathlib.Tactic.LinearCombination

/-!
# Disk coordinates above the plane

Use A and B with y² = AB and |x|² = (1−A)(1+B).
They will become sin²θ and sinh²ρ in the global metric.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real

def delta (x : ℂ) (y : ℝ) := ‖x‖^2 + y^2 - 1
def gap (x : ℂ) (y : ℝ) := √((delta x y)^2 + 4*y^2)
def angular (x : ℂ) (y : ℝ) := (gap x y - delta x y)/2
def radial (x : ℂ) (y : ℝ) := (gap x y + delta x y)/2

structure Chart (x : ℂ) (y A B : ℝ) : Prop where
  posA : 0 < A
  posB : 0 < B
  planar : ‖x‖^2 = (1-A)*(1+B)
  height : y^2 = A*B

variable {x : ℂ} {y A B : ℝ}

theorem chart (x : ℂ) (hy : 0 < y) : Chart x y (angular x y) (radial x y) := by
  have e : gap x y ^ 2 = (delta x y)^2 + 4*y^2 := Real.sq_sqrt (by positivity)
  have h : |delta x y| < gap x y := by
    have g : 0 ≤ gap x y := Real.sqrt_nonneg _
    nlinarith [sq_abs (delta x y), abs_nonneg (delta x y), sq_pos_of_pos hy]
  have a := le_abs_self (delta x y)
  have b := neg_le_abs (delta x y)
  constructor
  · unfold angular; linarith
  · unfold radial; linarith
  · unfold angular radial
    have d : delta x y = ‖x‖^2 + y^2 - 1 := rfl
    linear_combination e / 4 - d
  · unfold angular radial
    linear_combination -e / 4

theorem Chart.delta_eq (p : Chart x y A B) : delta x y = B - A := by
  rw [delta, p.planar, p.height]
  ring

theorem Chart.gap_eq (p : Chart x y A B) : gap x y = A+B := by
  rw [gap, p.delta_eq, p.height, show (B-A)^2 + 4*(A*B) = (A+B)^2 by ring,
    Real.sqrt_sq (add_pos p.posA p.posB).le]

theorem Chart.center (p : Chart x y A B) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ x = ((1+B:ℝ) : ℂ) * a ∧ (1+B)*‖a‖^2 = 1-A := by
  have h := p.posB
  have h1 : 0 < 1 + B := by positivity
  let a : ℂ := x / ((1+B:ℝ) : ℂ)
  have e : x = ((1+B:ℝ) : ℂ) * a := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1.ne')).symm
  have g := p.planar
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, mul_pow] at g
  have q : (1+B)*‖a‖^2 = 1-A := by
    apply mul_left_cancel₀ h1.ne'
    linear_combination g
  refine ⟨a,?_,e,q⟩
  nlinarith [p.posA, norm_nonneg a, mul_nonneg h.le (sq_nonneg ‖a‖)]

end
end Theory.Droplet
