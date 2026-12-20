import math.BMNBetheScaled

/-!
# The energy correction at fixed effective coupling
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology

structure Sequence (g d : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop where
  solves : ∀ᶠ J in atTop, Solution J n g d (x J)
  mode : Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n))

def mismatch (g : ℝ) (n : ℕ) :=
  2*g*(n:ℝ)^2*((frequency g n-1)/frequency g n)^2

def correction (g d : ℝ) (n : ℕ) := -2*(g*(n:ℝ)^2) + (1-d)*mismatch g n

variable {g d : ℝ} {n : ℕ} {x : ℕ → ℝ}

theorem Sequence.small (h : Sequence g d n x) : Tendsto x atTop (𝓝 0) := by
  apply (h.mode.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with J a
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem Sequence.momentum (h : Sequence g d n x) (hg : 0 ≤ g) :
    Tendsto (fun J : ℕ => J*(J*x J - phaseSize n)) atTop (𝓝 (drift g d 0 (phaseSize n))) := by
  have l := (near_drift hg d n).limit (inverse_limit.mono_right nhdsWithin_le_nhds) h.mode
  apply l.congr'
  filter_upwards [h.solves,eventually_gt_atTop 0] with J q j
  rw [q.scaled j hg,mul_inv_cancel_left₀ (by positivity)]

theorem Sequence.sine (h : Sequence g d n x) :
    Tendsto (fun J : ℕ => (J:ℝ)^2*(x J-sin (x J))) atTop (𝓝 0) := by
  have u := ((h.mode.pow 2).mul h.small).div_const 6
  rw [mul_zero,zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [h.solves] with J q
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sin_le q.pos.le))
  filter_upwards [h.solves] with J q
  linear_combination (J:ℝ)^2 * sin_ge_sub_cube q.pos.le

theorem Sequence.wave_rate (h : Sequence g d n x) (hg : 0 ≤ g) :
    Tendsto (fun J : ℕ => J*(waveNumber J (x J) - n)) atTop
      (𝓝 (drift g d 0 (phaseSize n)/π)) := by
  have u := ((h.momentum hg).sub h.sine).div_const π
  rw [sub_zero] at u
  apply u.congr
  intro J
  unfold phaseSize waveNumber
  field_simp
  ring

theorem Sequence.wave (h : Sequence g d n x) (hg : 0 ≤ g) :
    Tendsto (fun J : ℕ => waveNumber J (x J)) atTop (𝓝 (n:ℝ)) := by
  have u := ((h.wave_rate hg).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (n:ℝ)
  rw [zero_add] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with J j
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

theorem Sequence.freq_limit (h : Sequence g d n x) (hg : 0 ≤ g) :
    Tendsto (fun J : ℕ => freq J g (x J)) atTop (𝓝 (frequency g n)) :=
  (((h.wave hg).pow 2).const_mul g |>.const_add 1).sqrt

theorem correction_eq (hg : 0 ≤ g) (d : ℝ) (n : ℕ) :
    2*g*((n:ℝ)+n)*(drift g d 0 (phaseSize n)/π)/(frequency g n+frequency g n) =
      correction g d n := by
  have hp := frequency_pos hg n
  rw [drift,scaled_zero,zero_mul,response_zero d hp,phaseSize,correction,mismatch]
  field_simp
  ring

theorem Sequence.energy_rate (h : Sequence g d n x) (hg : 0 ≤ g) :
    Tendsto (fun J : ℕ => J*(energy J g (x J)-bulkEnergy g n)) atTop
      (𝓝 (correction g d n)) := by
  have hp := frequency_pos hg n
  have t := ((((h.wave hg).add_const (n:ℝ)).const_mul (2*g)).mul (h.wave_rate hg)).div
    ((h.freq_limit hg).add_const (frequency g n)) (by positivity)
  rw [correction_eq hg] at t
  apply t.congr
  intro J
  have a := freq_pos J hg (x J)
  rw [Pi.div_apply,energy,bulkEnergy,div_eq_iff (by positivity)]
  have q := freq_sq J hg (x J)
  rw [band] at q
  linear_combination 2*J*(square_frequency hg n-q)


theorem mismatch_formula (hg : 0 ≤ g) (n : ℕ) :
    mismatch g n = g^3 * (2*(n:ℝ)^6 / (frequency g n * (frequency g n+1))^2) := by
  have hp := frequency_pos hg n
  have h : frequency g n-1 = g*(n:ℝ)^2/(frequency g n+1) := by
    rw [eq_div_iff (by positivity)]
    linear_combination square_frequency hg n
  rw [mismatch,h]
  field_simp

theorem mismatch_pos (hg : 0 < g) (hn : 0 < n) : 0 < mismatch g n := by
  have hp := frequency_pos hg.le n
  rw [mismatch_formula hg.le]
  positivity

theorem matches_iff (hg : 0 < g) (hn : 0 < n) (d : ℝ) :
    correction g d n = -2*(g*(n:ℝ)^2) ↔ d = 1 := by
  simp [correction,(mismatch_pos hg hn).ne',sub_eq_zero]
  exact eq_comm

theorem bare_formula (hg : 0 ≤ g) (n : ℕ) :
    correction g 0 n = -4*g*(n:ℝ)^2/frequency g n + 2*g*n^2/frequency g n^2 := by
  have hp := frequency_pos hg n
  rw [correction,mismatch]
  field_simp
  ring

theorem third_order (n : ℕ) :
    Tendsto (fun g : ℝ => (correction g 0 n-correction g 1 n)/g^3)
      (𝓝[>] 0) (𝓝 ((n:ℝ)^6/2)) := by
  have k : Tendsto (fun g => frequency g n) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun g => frequency g n) := by unfold frequency; fun_prop
    simpa [frequency] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have t := tendsto_const_nhds (x := 2*(n:ℝ)^6) |>.div
    ((k.mul (k.add_const 1)).pow 2) (by norm_num)
  rw [show 2*(n:ℝ)^6/(1*(1+1))^2 = n^6/2 by ring] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  rw [Pi.div_apply,correction,correction,mismatch_formula hg.le]
  field_simp
  ring

end
end Theory.PlaneWave.Bethe
