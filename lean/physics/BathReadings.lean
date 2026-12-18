import math.BathReadings
import physics.GasCalibration
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Filter Topology Real ExperimentalConditions PairFreezeOut

open BathReadings

namespace BathReadings
variable {Y H : ℝ → ℝ} {s b r h : ℝ}

theorem equilibrium_start (a : BathExperiment Y H s b r h) : Y s = equilibrium b s := by
  have hs : 0 < s := by linarith [show 3 ≤ s from a.start]
  have eq := mul_left_cancel₀ a.reaction.ne' a.loading
  have e : Y s / s^3 = b * exp (-s) :=
    (sq_eq_sq₀ (div_nonneg a.initial (by positivity)) (mul_nonneg a.occupation.le
      (exp_pos _).le)).mp eq
  exact ((div_eq_iff (by positivity : s^3 ≠ 0)).mp e).trans (mul_comm _ _)

theorem clock (a : BathExperiment Y H s b r h) {x : ℝ} (hx : s ≤ x) :
    0 < H x ∧ (H x)^2 = h^2 / x^4 := by
  have hp : 0 < x := by linarith [show 3 ≤ s from a.start]
  have e : H x = h / x^2 := (eq_div_iff (by positivity)).mpr (a.expansion x hx)
  rw [e,div_pow,← pow_mul]
  exact ⟨div_pos a.clock (by positivity),rfl⟩

theorem balance (a : BathExperiment Y H s b r h) (x : ℝ) (hx : s ≤ x) :
    HasDerivAt Y (x^3 * source r b x (Y x / x^3) / (x * H x)) x := by
  have hp : 0 < x := by linarith [show 3 ≤ s from a.start]
  have nz := (mul_pos hp (clock a hx).1).ne'
  have e : 2 * backward r b x - 2 * forward Y r x = source r b x (Y x / x^3) := by
    rw [collision_term a.reaction.le]
    unfold backward forward
    ring
  have d := ((a.flights x hx).add_const (x^3 * (2 * backward r b x -
    2 * forward Y r x))).div_const (x * H x)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [error,sub_add_cancel,zero_add,mul_div_cancel_right₀ _ nz,smul_eq_mul,e]
    using d

theorem radiation_background (a : BathExperiment Y H s b r h) :
    Y s = equilibrium b s ∧ (∀ x ≥ s, 0 ≤ Y x) ∧
    (∀ x ≥ s, HasDerivAt Y (rhs (2*r/h) b x (Y x)) x) ∧
    (2*r/h) * equilibrium b s / s = tolerance H s b r := by
  have hs : 0 < s := by linarith [show 3 ≤ s from a.start]
  have eq (x : ℝ) (hx : s ≤ x) := freeze_out (hs.trans_le hx) a.clock
    (clock a hx).1.le (clock a hx).2 a.reaction.le (balance a x hx)
  exact ⟨equilibrium_start a,GasCalibration.nonnegative hs
    (div_pos (mul_pos (by norm_num) a.reaction) a.clock) a.occupation a.initial eq,eq,
    (tolerance_eq hs a.clock (a.expansion s le_rfl)).symm⟩

/-- The relative error is bounded by a function of the measured rates. -/
theorem freeze_bound (a : BathExperiment Y H s b r h) (x : ℝ) (hx : s ≤ x) :
    let ε := tolerance H s b r
    |Y x - equilibrium b s| ≤ ε * (1+ε)^2 * equilibrium b s := by
  obtain ⟨load,pos,_,budget⟩ := radiation_background a
  have he : 0 ≤ tolerance H s b r :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two a.reaction.le)
      (mul_nonneg a.occupation.le (exp_pos _).le)) (clock a le_rfl).1.le
  exact from_reaction a.start a.occupation.le a.reaction.le a.clock he pos load budget.le
    (fun _ ht => ⟨(clock a ht).1.le,(clock a ht).2⟩) (balance a) x hx
end BathReadings
end
end Theory
