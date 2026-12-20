import math.EuclideanWordInterference

/-!
# Exponentially close imaginary-time records can give opposite pulse predictions
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

namespace Pulse
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open Filter Topology
open scoped Real

def even (n : ℕ) := (model (decay (2*n))).table
def odd (n : ℕ) := (model (decay (2*n+1))).table

theorem bound (n : ℕ) (w : List (Symbol ℝ)) :
    ‖even n w - odd n w‖ ≤ 2 * Real.exp (-(n:ℝ)) := by
  rw [two_mul]
  have k := norm_sub_le_norm_sub_add_norm_sub (even n w) (baseline w) (odd n w)
  rw [norm_sub_rev (baseline w)] at k
  exact k.trans (add_le_add (error (by omega) w) (error (by omega) w))

/-- Both spectra are positive. The test may change with the cutoff. -/
theorem all_orders (k : ℕ) (w : ℕ → List (Symbol ℝ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * ‖even n (w n) - odd n (w n)‖) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^k * Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 2 * ((n:ℝ)^k * Real.exp (-(n:ℝ)))) atTop (𝓝 0)
      from by simpa using t.const_mul 2) (fun _ => by positivity)
  intro n
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound n _) (by positivity)

theorem exact_mismatch (n : ℕ) : even n ≠ odd n := by
  intro h
  have a := identify (r := decay (2*n)) (s := decay (2*n+1)) (congrFun h [some 0,some 0])
  have k := congrArg Subtype.val a
  simp [decay] at k

theorem instability (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ w, ‖even n w - odd n w‖ < ε) ∧
      even n ≠ odd n ∧ probability (2*n) π = 1 ∧ probability (2*n+1) π = 0 := by
  have h : Tendsto (fun n : ℕ => 2 * Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 2
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  exact ⟨fun w => lt_of_le_of_lt (bound n w) hn,exact_mismatch n,bright n,dark n⟩

end Pulse

end
end Theory.EuclideanWord
