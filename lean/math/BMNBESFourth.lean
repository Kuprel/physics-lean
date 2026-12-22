import math.BMNBESWeakGain
import math.BMNThreeSelection

/-!
# A nonzero fourth-order shift for every positive mode
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (freq energy)
open ThreeLoop (penalty)

def fourthShift (J n : ℕ) := -4 * zetaSum 3 * factor J * penalty J n

variable {J n : ℕ} {x : ℝ → ℝ}

theorem sinc_double (a : ℝ) : sinc (2*a) = sinc a * cos a := by
  by_cases h : a = 0
  · simp [h]
  rw [sinc_of_ne_zero (mul_ne_zero (by norm_num) h),sinc_of_ne_zero h,sin_two_mul]
  field_simp

theorem gain_algebra (J n : ℕ) (hs : sinc (angle J n) ≠ 0) :
    let a := angle J n
    gain (J*a) (J*a) a a 1 1 * (factor J*(4*zetaSum 3*sinc a*sinc (2*a))) / (J+1) =
      fourthShift J n := by
  let a := angle J n
  change gain (J*a) (J*a) a a 1 1 * (factor J*(4*zetaSum 3*sinc a*sinc (2*a))) / (J+1) = _
  have s : sinc a ≠ 0 := hs
  rw [gain,sub_self,sinc_zero,← two_mul a,sinc_double,fourthShift,penalty,firstCoeff,
    ← Bethe.sinc_identity]
  change _ = -4*zetaSum 3*factor J*
    (((J:ℝ)^2/π^2*(a*sinc a)^2)^3*cos a^2/(2*((J:ℝ)+1)))
  field_simp
  ring

theorem shift_neg (hn : 0 < n) (h : 2*n ≤ J) : fourthShift J n < 0 := by
  have a := zeta_pos (show 1 < 3 by decide)
  have b := factor_pos (show 0 < J by omega)
  have c := ThreeLoop.penalty_pos hn h
  rw [fourthShift]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) a) b) c

end
end Theory.PlaneWave.BES
