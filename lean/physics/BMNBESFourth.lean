import math.BMNBESFourth
import physics.BMNBESWeakGain

/-!
# A nonzero fourth-order shift for every positive mode
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (freq energy)
open ThreeLoop (penalty)

variable {J n : ℕ} {x : ℝ → ℝ}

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
