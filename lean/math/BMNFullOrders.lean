import math.BMNFullExistence

/-!
# Two orders of limits for the same two-loop operator
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Comparison Filter Topology
variable {n : ℕ} {g b : ℝ}

def AtFixedCoupling (g : ℝ) (n : ℕ) (b : ℝ) :=
  ∃ e : ℕ → ℝ, (∀ᶠ J in atTop, Actual J g (e J)) ∧
    Tendsto (fun J : ℕ => J*(e J-leading g n)) atTop (𝓝 b)

theorem fixed_iff (hg : 0 < g) (hi : Isolated g n) :
    AtFixedCoupling g n b ↔ b = after g n := by
  constructor
  · rintro ⟨e,ha,t⟩
    have u := (t.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (leading g n)
    rw [zero_add] at u
    have he : Tendsto e atTop (𝓝 (leading g n)) := by
      apply u.congr'
      filter_upwards [eventually_gt_atTop 0] with J hJ
      simp only [mul_div_cancel_left₀ _ (by positivity : (J:ℝ) ≠ 0),sub_add_cancel]
    exact tendsto_nhds_unique t (actual_rate hg hi he ha)
  rintro rfl
  obtain ⟨e,h,_,k⟩ := full_level hg hi
  exact ⟨e,h,k⟩

def weak (k : ℕ) := 8/(2*(k:ℝ)+1)

theorem weak_pos (k : ℕ) : 0 < weak k := by unfold weak; positivity

theorem weak_limit : Tendsto weak atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall weak_pos⟩
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ)<2)))

theorem no_resonance (k n : ℕ) : Isolated (weak k) n := by
  apply isolated_of (weak_pos k)
  intro m _ u
  unfold weak at u
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)] at u
  have e : (2:ℝ)*(m^2+n^2) = 2*k+1 := by linarith
  have : 2*(m^2+n^2) = 2*k+1 := by exact_mod_cast e
  omega

/-- The weak expansion first gives a zero coefficient of g²/J.
In the reverse order the coefficient along a sequence tending to
zero is strictly positive for every positive mode number. -/
theorem different_orders (hn : 0 < n) :
    (∀ᶠ J in atTop, ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Expansion f (firstCoeff J n) (secondCoeff J n)) ∧
    Tendsto (fun J : ℕ => J * (secondCoeff J n + (n:ℝ)^4/4)) atTop (𝓝 0) ∧
    Tendsto weak atTop (𝓝[>] 0) ∧
    (∀ k b, AtFixedCoupling (weak k) n b ↔
      (b-Modes.shift (weak k) n)/(weak k)^2 = (n:ℝ)^4/2) ∧ 0 < (n:ℝ)^4/2 := by
  refine ⟨large_trace hn,second_cancellation n,weak_limit,?_,by positivity⟩
  intro k b
  rw [fixed_iff (weak_pos k) (no_resonance k n),
    div_eq_iff (pow_ne_zero 2 (weak_pos k).ne'),after,Modes.shift]
  constructor <;> intro h <;> linear_combination h

end
end Theory.PlaneWave.FullTrace
