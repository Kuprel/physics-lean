import physics.BMNBESLargeRoots
import math.BMNBetheRate

/-!
# The first curvature correction from the full two-particle phase
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open Bethe (energy freq waveNumber band drift)

variable {g : ℝ} {n : ℕ} {x : ℕ → ℝ}

theorem Family.momentum (s : Family g n x) (hg : 0 < g) :
    Tendsto (fun J : ℕ => J*(J*x J - phaseSize n)) atTop
      (𝓝 (drift g 1 0 (phaseSize n))) := by
  have m := s.mode hg
  have a := m.mul ((((large_freq g tendsto_id m).sub_const 1).mul
    (large_response hg tendsto_id m)).sub_const 1)
  simp only [id_eq] at a
  rw [drift,zero_mul]
  apply a.congr'
  filter_upwards [s.solves] with J h
  have v := h.zero
  rw [residual] at v
  linear_combination -J*v

theorem Family.sine (s : Family g n x) (hg : 0 < g) :
    Tendsto (fun J : ℕ => (J:ℝ)^2*(x J-sin (x J))) atTop (𝓝 0) := by
  have m := s.mode hg
  have u := ((m.pow 2).mul (small_angle tendsto_id m)).div_const 6
  rw [mul_zero,zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [s.solves] with J q
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sin_le q.pos.le))
  filter_upwards [s.solves] with J q
  linear_combination (J:ℝ)^2 * sin_ge_sub_cube q.pos.le

theorem Family.wave_rate (s : Family g n x) (hg : 0 < g) :
    Tendsto (fun J : ℕ => J*(waveNumber J (x J) - n)) atTop
      (𝓝 (drift g 1 0 (phaseSize n)/π)) := by
  have u := ((s.momentum hg).sub (s.sine hg)).div_const π
  rw [sub_zero] at u
  apply u.congr
  intro J
  unfold phaseSize waveNumber
  field_simp
  ring

theorem Family.energy_rate (s : Family g n x) (hg : 0 < g) :
    Tendsto (fun J : ℕ => J*(energy J g (x J)-bulkEnergy g n)) atTop
      (𝓝 (-2*(g*(n:ℝ)^2))) := by
  have hp := frequency_pos hg.le n
  have m := s.mode hg
  have w := large_wave tendsto_id m
  rw [phaseSize,mul_div_cancel_right₀ _ pi_ne_zero] at w
  have f := large_freq g tendsto_id m
  rw [Bethe.scaled_zero] at f
  have t := ((((w.add_const (n:ℝ)).const_mul (2*g)).mul (s.wave_rate hg)).div
    (f.add_const (frequency g n)) (by positivity))
  simp only [id_eq] at t
  rw [Bethe.correction_eq hg.le,Bethe.correction,sub_self,zero_mul,add_zero] at t
  apply t.congr
  intro J
  have a := Bethe.freq_pos J hg.le (x J)
  rw [Pi.div_apply,energy,bulkEnergy,div_eq_iff (by positivity)]
  have q := Bethe.freq_sq J hg.le (x J)
  rw [band] at q
  linear_combination 2*J*(square_frequency hg.le n-q)

theorem level_rate (hg : 0 < g) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*(level J n g-bulkEnergy g n)) atTop (𝓝 (-2*(g*(n:ℝ)^2))) :=
  (selected hg hn).energy_rate hg

end
end Theory.PlaneWave.BES
