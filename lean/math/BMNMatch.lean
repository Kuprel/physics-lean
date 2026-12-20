import math.BMNCoefficients
import math.BMNLimits

/-!
# A two-loop comparison with no anomalous dimension as a hypothesis
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Filter Topology Real

theorem particle_limit (n : ℕ) :
    Tendsto (fun J => (firstCoeff J n,secondCoeff J n)) atTop
      (𝓝 ((n:ℝ)^2,-(n:ℝ)^4/4)) :=
  (first_limit n).prodMk_nhds (second_limit n)

theorem second_cancellation (n : ℕ) :
    Tendsto (fun J : ℕ => J * (secondCoeff J n + (n:ℝ)^4/4)) atTop (𝓝 0) := by
  have d := (second_rate n).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply d.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with J hJ
  field_simp

theorem large_trace {n : ℕ} (hn : 0 < n) :
    ∀ᶠ J in atTop, ∃ f : ℝ → ℝ,
      (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Expansion f (firstCoeff J n) (secondCoeff J n) := by
  filter_upwards [eventually_ge_atTop (2*n)] with J hJ
  exact particle_expansion (by omega) hJ

theorem physical_string {n : ℕ} (hn : 0 < n) {g : ℝ} (hg : 0 ≤ g) :
    ∃ w > 0, Stationary g (travel w n) ∧ Stationary g (travel w (-(n:ℤ))) ∧
      IsLeast (allowed w n) (bulkShift g n + 2) := by
  have hw := frequency_pos hg n
  have h := (both_directions hg hw n).mpr rfl
  exact ⟨_,hw,h.1,h.2,by rw [bulkShift,sub_add_cancel]; exact first_pair hn hw⟩

/-- The large-J limit is on the coefficients. The neighborhood of zero
coupling in the first conjunct can depend on J. -/
theorem two_loop_match {n : ℕ} (hn : 0 < n) :
    (∀ᶠ J in atTop, ∃ f : ℝ → ℝ,
      (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Expansion f (firstCoeff J n) (secondCoeff J n)) ∧
    (∀ g : ℝ, 0 ≤ g → ∃ w > 0,
      Stationary g (travel w n) ∧ Stationary g (travel w (-(n:ℤ))) ∧
      IsLeast (allowed w n) (bulkShift g n + 2)) ∧
    Expansion (fun g => bulkShift g n) ((n:ℝ)^2) (-(n:ℝ)^4/4) ∧
    Tendsto (fun J => (firstCoeff J n,secondCoeff J n)) atTop
      (𝓝 ((n:ℝ)^2,-(n:ℝ)^4/4)) :=
  ⟨large_trace hn,fun _ => physical_string hn,string_expansion n,particle_limit n⟩

theorem finite_comparison {J n : ℕ} (hJ : 2 ≤ J) (h : 2*n ≤ J) {g : ℝ}
    (hg : 0 ≤ g) (hwin : g ≤ window J n) :
    ∃ a, Actual J g a ∧
      |(a - bulkShift g n) -
        (g*(firstCoeff J n - (n:ℝ)^2) + g^2*(secondCoeff J n + (n:ℝ)^4/4))| ≤
        (constant J n + (n:ℝ)^6/8)*g^3 := by
  obtain ⟨a,ha,d⟩ := actual_bound hJ h (show |g| ≤ window J n by rwa [abs_of_nonneg hg])
  obtain ⟨lo,hi⟩ := bulk_bounds hg n
  rw [abs_of_nonneg hg,quadratic,abs_le] at d
  refine ⟨a,ha,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

end
end Theory.PlaneWave
