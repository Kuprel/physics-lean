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

theorem fourth (hn : 0 < n) (h : 2*n ≤ J) (s : ∀ᶠ g in 𝓝[>] 0, Solution J n g (x g)) :
    Tendsto (fun g => (energy J g (x g) - Bethe.level J n g 0)/g^4) (𝓝[>] 0)
      (𝓝 (fourthShift J n)) := by
  have p := weak_roots s
  have b := Bethe.root_first hn h (left_mem_Icc.mpr zero_le_one)
  have u := b.value
  have a : sinc (angle J n) ≠ 0 := (sinc_pos ⟨(Bethe.angle_pos J hn).le,(angle_lt h).le⟩).ne'
  have m := weak_slope J p u
  have t := ((weak_transfer J p u a).mul (weak_series_g (show 0 < J by omega) p)).div
    m (by positivity)
  rw [gain_algebra J n a] at t
  apply t.congr'
  filter_upwards [s,self_mem_nhdsWithin,m.eventually_ne (by positivity)] with g v hg k
  change 0 < g at hg
  have q : Bethe.Solution J n g 0 (Bethe.branchRoot J n 0 g) :=
    Bethe.root_solves hn h hg.le (left_mem_Icc.mpr zero_le_one)
  have r := v.energy_difference q hg.le
  rw [Pi.div_apply,Bethe.level,← Bethe.branchRoot]
  field_simp
  linear_combination -r

theorem level_fourth (hn : 0 < n) (h : 2*n ≤ J) :
    Tendsto (fun g => (level J n g - Bethe.level J n g 0)/g^4) (𝓝[>] 0)
      (𝓝 (fourthShift J n)) := by
  apply fourth (x := root J n) hn h
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact root_solves hn h (show 0 < g from hg).le

end
end Theory.PlaneWave.BES
