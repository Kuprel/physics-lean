import math.BMNCutoffCharge

/-!
# Three choices of bandwidth at the same charge and coupling
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology Real

def charge (k : ℕ) := k^6

def band (p k : ℕ) := k^p-1

theorem charge_grows : Tendsto charge atTop atTop :=
  tendsto_pow_atTop (by decide : 6 ≠ 0)

theorem band_grows {p : ℕ} (hp : p ≠ 0) : Tendsto (band p) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop hp)

theorem band_count {k : ℕ} (hk : 0 < k) (p : ℕ) :
    (band p k:ℝ)+1 = (k:ℝ)^p := by
  have h : band p k + 1 = k^p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ hk.ne'))
  exact_mod_cast h

theorem band_scale {k : ℕ} (hk : 0 < k) (p : ℕ) :
    load (band p k) (inverseCharge charge k) = ((k:ℝ)^p)^2 / (k:ℝ)^6 := by
  rw [load_eq,band_count hk,charge,Nat.cast_pow]

theorem wave_one (q : ℝ) :
    topValue 1 1 q = -2-q/8 ∧ denom 1 q = 1-q/2 ∧ light 1 1^2 = 1/4 := by
  have h : light 1 1^2 = 1/4 := by
    norm_num [light,frequency,Modes.size,Modes.multiplicity,div_pow,mul_pow]
  rw [topValue,h,denom,slope,Modes.shift]
  norm_num
  constructor <;> ring

theorem below : Achieved atTop (band 2) charge 1 1 (-2) := by
  have a := (charge_threshold (by norm_num : (0:ℝ) < 1)
    (band_grows (by decide : 2 ≠ 0)) charge_grows 1).mpr
  norm_num at a
  apply a
  have t : Tendsto (fun k : ℕ => 1/(k:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [band_count hk,charge,Nat.cast_pow]
  field_simp

theorem comparable : Achieved atTop (band 3) charge 1 1 (-17/4) := by
  have r := charge_regime (band_grows (by decide : 3 ≠ 0)) charge_grows
  have q : Tendsto (fun k => load (band 3 k) (inverseCharge charge k)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [band_scale hk]
    field_simp
  have a := finite_scale (by norm_num : (0:ℝ) < 1) r 1 q
  have d : denom 1 1 ≠ 0 := by rw [(wave_one 1).2.1]; norm_num
  have x := a.exists_level d (by norm_num) r
  rw [achieved_iff charge_grows]
  rw [show (-17:ℝ)/4 = topValue 1 1 1 / denom 1 1 by
    rw [(wave_one 1).1,(wave_one 1).2.1]; norm_num]
  exact x

theorem above : Achieved atTop (band 4) charge 1 1 (1/4) := by
  have r := charge_regime (band_grows (by decide : 4 ≠ 0)) charge_grows
  have a : Tendsto (fun k => load (band 4 k) (inverseCharge charge k)) atTop atTop := by
    have t : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [band_scale hk]
    field_simp
  rw [achieved_iff charge_grows,← (wave_one 0).2.2]
  exact (fast_prediction (by norm_num) r 1 a).1

theorem three_limits :
    Achieved atTop (band 2) charge 1 1 (-2) ∧ Achieved atTop (band 3) charge 1 1 (-17/4) ∧
      Achieved atTop (band 4) charge 1 1 (1/4) := ⟨below,comparable,above⟩

end
end Theory.PlaneWave.Cutoff
