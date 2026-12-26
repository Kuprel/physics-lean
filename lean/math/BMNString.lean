import math.BMNPair

/-!
# The string energy with a uniform third order error bound
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def bulkShift (g : ℝ) (n : ℕ) := bulkEnergy g n - 2

theorem square_frequency {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    frequency g n ^ 2 = 1 + g*(n:ℝ)^2 := Real.sq_sqrt (by positivity)

theorem at_least_one {g : ℝ} (hg : 0 ≤ g) (n : ℕ) : 1 ≤ frequency g n := by
  rw [frequency,Real.le_sqrt (by norm_num) (by positivity)]
  simpa using (show 0 ≤ g*(n:ℝ)^2 by positivity)

theorem bulk_zero (n : ℕ) : bulkEnergy 0 n = 2 := by
  simp [bulkEnergy,frequency]

theorem exact_remainder {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    bulkShift g n - (g*(n:ℝ)^2 - g^2*n^4/4) =
      g^3*n^6*(frequency g n+3)/(4*(frequency g n+1)^3) := by
  have a := at_least_one hg n
  have hp : 0 < frequency g n + 1 := by linarith
  let x := g*(n:ℝ)^2
  have d : x = (frequency g n)^2 - 1 := by
    rw [square_frequency hg]
    unfold x
    ring
  rw [show g^2*(n:ℝ)^4 = x^2 by unfold x; ring,
    show g^3*(n:ℝ)^6 = x^3 by unfold x; ring]
  change 2*frequency g n - 2 - (x-x^2/4) = _
  rw [d]
  field_simp
  ring

theorem bulk_bounds {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    0 ≤ bulkShift g n - (g*(n:ℝ)^2 - g^2*n^4/4) ∧
    bulkShift g n - (g*(n:ℝ)^2 - g^2*n^4/4) ≤ g^3*n^6/8 := by
  rw [exact_remainder hg]
  have a := at_least_one hg n
  have b : 0 < frequency g n := frequency_pos hg n
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)]
    have p : 2*(frequency g n + 3) ≤ (frequency g n + 1)^3 := by
      have e : 0 ≤ (frequency g n-1)*((frequency g n)^2+4*frequency g n+5) :=
        mul_nonneg (sub_nonneg.mpr a) (by positivity)
      linarith
    linear_combination (4*g^3*(n:ℝ)^6)*p

theorem bulk_cubic (n : ℕ) :
    Tendsto (fun g : ℝ => (bulkShift g n - (g*(n:ℝ)^2 - g^2*n^4/4))/g^3)
      (𝓝[>] 0) (𝓝 ((n:ℝ)^6/8)) := by
  let f (g : ℝ) := (n:ℝ)^6*(frequency g n+3)/(4*(frequency g n+1)^3)
  have c : ContinuousAt f 0 := by
    have h : Continuous (fun g => frequency g n) := by unfold frequency; fun_prop
    unfold f
    exact ContinuousAt.div₀ (continuousAt_const.mul (h.continuousAt.add continuousAt_const))
      (continuousAt_const.mul ((h.continuousAt.add continuousAt_const).pow _))
      (by simp [frequency])
  rw [show (n:ℝ)^6/8 = f 0 by simp [f,frequency]; ring]
  apply c.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have p : 0 < g := hg
  rw [exact_remainder p.le]
  unfold f
  field_simp

end
end Theory.PlaneWave
