import math.D3ChargeThreshold
import math.FluxMomentPower

/-!
# A positive position measure cannot match both charge transitions

The charge-six emission eventually overtakes the charge-five
emission at the same harmonic. This is forbidden for multiplication
by c z² between monomials with any common positive measure.
-/
namespace Theory.Giant.Sea.SmallCharge
noncomputable section
set_option autoImplicit false
open Droplet.SingleCoordinate MeasureTheory

def common (N : ℕ) := dressing N 2 ^ 2 * ((N:ℝ)-4) /
  (lightWeight N 2 * retained N 5 * retained N 6)

variable {N : ℕ}

theorem common_pos (h : 6 ≤ N) : 0 < common N := by
  have a := positive_dressing (by decide : 2 ≤ (2:ℕ)) N
  have b := light_pos (by decide : 2 ≤ (2:ℕ)) (by omega : 2 ≤ N)
  have c := survival_positive h (by decide)
  have d := survival_positive (show 5 ≤ N by omega) (by decide)
  have e : (4:ℝ) < N := by exact_mod_cast (by omega : 4 < N)
  unfold common
  positivity

theorem comparison (h : 6 ≤ N) :
    ‖extremal N 6 2‖^2 - ‖extremal N 5 2‖^2 = common N * difference N := by
  have a : 5 ≤ N := by omega
  have f := survival_positive a (by decide)
  have g := survival_positive h (by decide)
  rw [squared h (by decide) le_rfl,squared a (by decide) le_rfl,strength,strength,
    common,difference,← at_three (by omega : 3 ≤ N),← at_four (by omega : 4 ≤ N),
    ← at_five a,← at_six h]
  norm_num [Nat.ascFactorial,Nat.cast_sub h,Nat.cast_sub a]
  field_simp
  ring

theorem reversal (h : 6 ≤ N) :
    (‖extremal N 5 2‖^2 < ‖extremal N 6 2‖^2 ↔ 26 ≤ N) ∧
    (‖extremal N 6 2‖^2 < ‖extremal N 5 2‖^2 ↔ N ≤ 25) := by
  constructor
  · rw [← sub_pos,comparison h,mul_pos_iff_of_pos_left (common_pos h)]
    exact (signs h).1
  rw [← sub_neg,comparison h,← mul_zero (common N),mul_lt_mul_iff_right₀ (common_pos h)]
  exact (signs h).2

theorem impossible (h : 26 ≤ N) (μ : Measure ℂ) (c a b a' b' : ℂ)
    (pa : a ≠ 0) (pb : b ≠ 0) (pa' : a' ≠ 0) (pb' : b' ≠ 0)
    (s : ∀ m ∈ Set.Icc (N-6) (N-3), State μ m) :
    ¬ (‖Droplet.SingleCoordinate.signal μ (N-6) 2 c a b‖^2 = ‖extremal N 6 2‖^2 ∧
       ‖Droplet.SingleCoordinate.signal μ (N-5) 2 c a' b'‖^2 = ‖extremal N 5 2‖^2) := by
  rintro ⟨x,y⟩
  have t := restriction (m := N-6) (q := 2)
    (s _ ⟨by omega,by omega⟩) (s _ ⟨by omega,by omega⟩)
    (s _ ⟨by omega,by omega⟩) (s _ ⟨by omega,by omega⟩) c pa pb pa' pb'
  rw [x,show N-6+1 = N-5 by omega,y] at t
  exact ((reversal (by omega : 6 ≤ N)).1.mpr h).not_ge t

end
end Theory.Giant.Sea.SmallCharge
