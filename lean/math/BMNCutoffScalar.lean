import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Elimination of the two collective amplitudes
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

/-- Coefficients in the two equations aP-bQ = l y and bP+cQ = h y. -/
structure System where
  a : ℝ
  b : ℝ
  c : ℝ

namespace System
variable (K : System) (l h z d : ℝ)

def det := K.a*K.c + K.b^2
def left := K.c*l + K.b*h
def right := K.a*h - K.b*l
def numerator := l*K.left l h - h*K.right l h
def scalar := d*K.det - z*K.numerator l h

theorem solve_left :
    K.a*K.left l h - K.b*K.right l h = l*K.det := by
  unfold left right det
  ring

theorem solve_right :
    K.b*K.left l h + K.c*K.right l h = h*K.det := by
  unfold left right det
  ring

theorem singular {y P Q : ℝ} (hy : d*y = z*(l*P - h*Q))
    (hp : K.a*P - K.b*Q = l*y) (hq : K.b*P + K.c*Q = h*y)
    (v : y ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0) :
    K.scalar l h z d = 0 := by
  unfold scalar numerator left right det
  rcases v with e|e|e
  · refine ((mul_eq_zero (b := y)).mp ?_).resolve_right e
    linear_combination
      (K.a*K.c+K.b^2)*hy + z*(l*K.c+h*K.b)*hp + z*(l*K.b-h*K.a)*hq
  · refine ((mul_eq_zero (b := P)).mp ?_).resolve_right e
    linear_combination
      (l*K.c+K.b*h)*hy + (d*K.c+z*h^2)*hp + (d*K.b-z*h*l)*hq
  · refine ((mul_eq_zero (b := Q)).mp ?_).resolve_right e
    linear_combination
      (K.a*h-K.b*l)*hy + (-d*K.b+z*l*h)*hp + (d*K.a-z*l^2)*hq

end System

end
end Theory.PlaneWave.Cutoff
