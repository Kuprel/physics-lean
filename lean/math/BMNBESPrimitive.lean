import math.BMNBESKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A monotone integral comparison for the gamma phase at large coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology Set

def ramp (b x : ℝ) := π/2-arctan (x/b)
def primitive (b x : ℝ) := x*ramp b x + (b/2)*log (x^2+b^2)
def staircase (b : ℝ) (n : ℕ) := ∑ k ∈ range n, arctan (b/((k:ℝ)+1))

variable {b x : ℝ}

theorem ramp_pos (b x : ℝ) : 0 < ramp b x := sub_pos.mpr (arctan_lt_pi_div_two _)

theorem ramp_eq (hb : 0 < b) (hx : 0 < x) : ramp b x = arctan (b/x) := by
  rw [ramp,← arctan_inv_of_pos (div_pos hx hb),inv_div]

theorem ramp_anti (hb : 0 < b) : Antitone (ramp b) :=
  fun _ _ h => sub_le_sub_left (arctan_le_arctan_iff.mpr
    (div_le_div_of_nonneg_right h hb.le)) _

theorem primitive_zero (b : ℝ) : primitive b 0 = b*log b := by
  rw [primitive,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,zero_add,log_pow]
  push_cast
  ring

theorem ramp_deriv (hb : 0 < b) (x : ℝ) :
    HasDerivAt (ramp b) (-b/(x^2+b^2)) x := by
  have d := (((hasDerivAt_id' x).div_const b).arctan).const_sub (π/2)
  convert! d using 1
  field_simp
  ring

theorem primitive_deriv (hb : 0 < b) (x : ℝ) :
    HasDerivAt (primitive b) (ramp b x) x := by
  have t := ((((hasDerivAt_id' x).pow 2).add_const (b^2)).log
    (show x^2+b^2 ≠ 0 by positivity)).const_mul (b/2)
  convert! ((hasDerivAt_id' x).mul (ramp_deriv hb x)).add t using 1
  norm_num
  field_simp
  ring

theorem step_bounds (hb : 0 < b) (x : ℝ) :
    ramp b (x+1) ≤ primitive b (x+1) - primitive b x ∧
    primitive b (x+1) - primitive b x ≤ ramp b x := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (primitive b) (ramp b)
    (show x < x+1 by linarith)
    (fun t _ => (primitive_deriv hb t).continuousAt.continuousWithinAt)
    (fun t _ => primitive_deriv hb t)
  rw [add_sub_cancel_left,div_one] at e
  rw [← e]
  exact ⟨ramp_anti hb hu.2.le,ramp_anti hb hu.1.le⟩

theorem staircase_bounds (hb : 0 < b) (n : ℕ) :
    0 ≤ primitive b n - b*log b - staircase b n ∧
    primitive b n - b*log b - staircase b n ≤ π/2-ramp b n := by
  induction n with
  | zero => simp [primitive_zero b,staircase,ramp]
  | succ n ih =>
    rw [Nat.cast_succ,staircase,sum_range_succ,← ramp_eq hb (by positivity)]
    rw [staircase] at ih
    have k := step_bounds hb n
    constructor <;> linarith [ih.1,ih.2,k.1,k.2]

end
end Theory.PlaneWave.BES
