import math.BMNFullOrders
import math.BMNCutoffExcluded

/-!
# No growing sharp pair cutoff repairs the reversed limit
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Filter Topology Cutoff
variable {n : ℕ} {g b : ℝ}

theorem between (hg : 0 < g) (hn : 0 < n) (small : g*(n:ℝ)^2 ≤ 4) :
    Modes.shift g n < after g n ∧ after g n < light g n^2 := by
  have a : after g n = Modes.shift g n + g^2*(n:ℝ)^4/2 := by
    unfold after Modes.shift
    ring
  have b : after g n = g*n^2*(g*(n:ℝ)^2-4)/2 := by unfold after; ring
  constructor
  · rw [a]
    exact lt_add_of_pos_right _ (by positivity)
  rw [light_square hg.le hn,b]
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr small)) (by norm_num))
    (by positivity)

/-- Compare the 1/J coefficients after subtracting each model's
own leading dispersion. J is arbitrary on the particle side and
can run through any cofinal sequence on the string side. -/
theorem incompatible (hg : 0 < g) (hn : 0 < n) (small : g*(n:ℝ)^2 ≤ 4)
    (hi : Isolated g n) {M J : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hJ : Tendsto J atTop atTop) :
    ¬ ∃ b, AtFixedCoupling g n b ∧ Achieved atTop M J g n b := by
  rintro ⟨x,h,k⟩
  rw [(fixed_iff hg hi).mp h] at k
  obtain ⟨u,v⟩ := between hg hn small
  exact excluded hg (charge_regime hM hJ) u v ((achieved_iff hJ M _ _ _).mp k)

theorem one_isolated : Isolated 1 1 := by
  apply isolated_of (by norm_num)
  intro m _ h
  have z : (m:ℝ)^2 = 3 := by norm_num at h; linarith
  have a : m^2 = 3 := by exact_mod_cast z
  rcases le_or_gt m 1 with b|b
  · have t : m^2 ≤ 1^2 := Nat.pow_le_pow_left b 2
    omega
  have t : 2^2 ≤ m^2 := Nat.pow_le_pow_left b 2
  omega

theorem first_countercheck {M J : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hJ : Tendsto J atTop atTop) :
    AtFixedCoupling 1 1 (-3/2) ∧ ¬ Achieved atTop M J 1 1 (-3/2) := by
  have a : AtFixedCoupling 1 1 (-3/2) := by
    rw [fixed_iff (by norm_num) one_isolated]
    norm_num [after]
  exact ⟨a,fun h => incompatible (by norm_num) (by decide) (by norm_num)
    one_isolated hM hJ ⟨_,a,h⟩⟩

end
end Theory.PlaneWave.FullTrace
