import FromAxioms.GasCalibration

/-!
# Freeze-out from finite reaction counts

The clock is the inverse temperature in units of the particle mass.
Calibrate the Hubble rate on the expanding radiation branch. Loading
uses equality of the two event counts, not a prescribed abundance.
Each forward event removes two particles and its reverse restores two.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Real SourceNode PairFreezeOut

namespace BathReadings

def forward (Y : ℝ → ℝ) (r x : ℝ) := r * (Y x / x^3)^2
def backward (r b x : ℝ) := r * (b * exp (-x))^2

/-- Discrepancy between a short comoving count and its event prediction,
per unit change of inverse temperature. -/
def error (Y H : ℝ → ℝ) (r b x t : ℝ) :=
  t⁻¹ * (Y (x+t) - Y x) * (x * H x) -
    x^3 * (2 * backward r b x - 2 * forward Y r x)

end BathReadings
open BathReadings

structure SourceNode.A19.bath (Y H : ℝ → ℝ) (s b r h ε : ℝ) : Prop where
  start : 3 ≤ s
  occupation : 0 < b
  reaction : 0 < r
  clock : 0 < h
  expansion : ∀ x ≥ s, H x * x^2 = h
  initial : 0 ≤ Y s
  loading : forward Y r s = backward r b s
  flights : ∀ x ≥ s, Tendsto (error Y H r b x) (𝓝[≠] 0) (𝓝 0)
  late : 2 * r * (b * exp (-s)) ≤ ε * H s

namespace BathReadings
variable {Y H : ℝ → ℝ} {s b r h ε : ℝ}

theorem equilibrium_start (a : A19.bath Y H s b r h ε) : Y s = equilibrium b s := by
  have hs : 0 < s := by linarith [a.start]
  have eq := mul_left_cancel₀ a.reaction.ne' a.loading
  have e : Y s / s^3 = b * exp (-s) :=
    (sq_eq_sq₀ (div_nonneg a.initial (by positivity)) (mul_nonneg a.occupation.le
      (exp_pos _).le)).mp eq
  exact ((div_eq_iff (by positivity : s^3 ≠ 0)).mp e).trans (mul_comm _ _)

theorem clock (a : A19.bath Y H s b r h ε) {x : ℝ} (hx : s ≤ x) :
    0 < H x ∧ (H x)^2 = h^2 / x^4 := by
  have hp : 0 < x := by linarith [a.start]
  have e : H x = h / x^2 := (eq_div_iff (by positivity)).mpr (a.expansion x hx)
  rw [e,div_pow,← pow_mul]
  exact ⟨div_pos a.clock (by positivity),rfl⟩

theorem balance (a : A19.bath Y H s b r h ε) (x : ℝ) (hx : s ≤ x) :
    HasDerivAt Y (x^3 * source r b x (Y x / x^3) / (x * H x)) x := by
  have hp : 0 < x := by linarith [a.start]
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

theorem radiation_background (a : A19.bath Y H s b r h ε) :
    Y s = equilibrium b s ∧ (∀ x ≥ s, 0 ≤ Y x) ∧
    (∀ x ≥ s, HasDerivAt Y (rhs (2*r/h) b x (Y x)) x) ∧
    (2*r/h) * equilibrium b s / s ≤ ε := by
  have hs : 0 < s := by linarith [a.start]
  have eq (x : ℝ) (hx : s ≤ x) := freeze_out (hs.trans_le hx) a.clock
    (clock a hx).1.le (clock a hx).2 a.reaction.le (balance a x hx)
  refine ⟨equilibrium_start a,GasCalibration.nonnegative hs
    (div_pos (mul_pos (by norm_num) a.reaction) a.clock) a.occupation a.initial eq,eq,?_⟩
  apply le_of_mul_le_mul_right _ (clock a le_rfl).1
  refine le_trans (le_of_eq ?_) a.late
  unfold equilibrium
  rw [show H s = h/s^2 from (eq_div_iff (by positivity)).mpr (a.expansion s le_rfl)]
  have := a.clock
  field_simp

theorem freeze_bound (a : A19.bath Y H s b r h ε) (x : ℝ) (hx : s ≤ x) :
    |Y x - equilibrium b s| ≤ ε * (1+ε)^2 * equilibrium b s := by
  obtain ⟨load,pos,_,budget⟩ := radiation_background a
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((mul_nonneg (mul_nonneg zero_le_two a.reaction.le)
      (mul_nonneg a.occupation.le (exp_pos _).le)).trans a.late) (clock a le_rfl).1
  exact from_reaction a.start a.occupation.le a.reaction.le a.clock he pos load budget
    (fun _ ht => ⟨(clock a ht).1.le,(clock a ht).2⟩) (balance a) x hx

end BathReadings
end
end FromAxioms
