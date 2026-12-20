import math.BMNBESKinematics
import math.BMNBESDual

/-!
# One relative asymptotic for all paths from weak to strong coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (energy freq)

/-- The energy displacement as a fraction of the cubic large-charge discrepancy. -/
def fraction (J n : ℕ) (g : ℝ) :=
  -2 * J * (level J n g - Bethe.level J n g 0) / (g^3*(n:ℝ)^6)

variable {n : ℕ} {g x : ℕ → ℝ}

theorem couplings_pos (a : Tendsto g atTop (𝓝[>] 0)) :
    ∀ᶠ J in atTop, 0 < coupling J (g J) := by
  filter_upwards [eventually_gt_atTop 0,a.eventually self_mem_nhdsWithin] with J h q
  exact coupling_pos h q

theorem crossover_energy (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n)
    (s : ∀ᶠ J in atTop, Solution J n (g J) (x J))
    (b : Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n))) :
    Tendsto (fun J : ℕ => J*(energy J (g J) (x J)-Bethe.level J n (g J) 0) /
      (g J^3*curve (coupling J (g J)))) atTop (𝓝 (-(n:ℝ)^6/2)) := by
  have t := a.mono_right nhdsWithin_le_nhds
  have c := running_bare a hn
  have r := relative_series (couplings_pos a) (small_angle tendsto_id b)
    (running_freq tendsto_id t b)
  have d := running_slope t b c
  have u := ((running_transfer t b c).mul r).div d (by norm_num)
  simp only [id_eq,sinc_zero,mul_zero,mul_one,div_one] at u
  apply u.congr'
  filter_upwards [s,a.eventually self_mem_nhdsWithin,eventually_ge_atTop (2*n),
    d.eventually_ne one_ne_zero] with J z hg h hq
  change 0 < g J at hg
  have hj : 0 < J := by omega
  have p := curve_pos (coupling_pos hj hg)
  let y := Bethe.root J n (g J) 0
  have e := z.energy_difference (Bethe.root_solves hn h hg.le
    (left_mem_Icc.mpr zero_le_one)) hg.le
  change slopeFactor J (g J) (x J) y / (J:ℝ) ≠ 0 at hq
  have ne : slopeFactor J (g J) (x J) y ≠ 0 := (div_ne_zero_iff.mp hq).1
  unfold y at ne
  rw [Pi.div_apply,Bethe.level]
  field_simp
  linear_combination -e

theorem crossover (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) :
    Tendsto (fun J => fraction J n (g J) / curve (coupling J (g J))) atTop (𝓝 1) := by
  have s : ∀ᶠ J in atTop, Solution J n (g J) (root J n (g J)) := by
    filter_upwards [eventually_ge_atTop (2*n),a.eventually self_mem_nhdsWithin] with J h hg
    exact root_solves hn h (show 0 < g J from hg).le
  have v := (crossover_energy a hn s (running_selected a hn)).const_mul (-2/(n:ℝ)^6)
  rw [show -2/(n:ℝ)^6 * (-(n:ℝ)^6/2) = 1 by field_simp] at v
  apply v.congr
  intro J
  rw [fraction,level,div_mul_eq_div_div,div_mul_eq_div_div]
  ring

theorem crossover_error (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) :
    Tendsto (fun J => fraction J n (g J) - curve (coupling J (g J))) atTop (𝓝 0) := by
  have t := (crossover a hn).sub_const 1
  rw [sub_self] at t
  have u := t.zero_mul_isBoundedUnder_le (g := fun J => curve (coupling J (g J)))
    (isBoundedUnder_of_eventually_le (a := 1) ((couplings_pos a).mono fun i hi => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (curve_pos hi)]
      exact (curve_lt hi).le))
  apply u.congr'
  filter_upwards [couplings_pos a] with i hi
  rw [sub_mul,div_mul_cancel₀ _ (curve_pos hi).ne',one_mul]

end
end Theory.PlaneWave.BES
