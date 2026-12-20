import math.EventDeficitWidth

/-!
# A measured error bound for the orbital rate ratio

Let y denote a single counter-rotating gate phase in turns.
The measured ratio (1-y)/y always overestimates the true rate
ratio. Its squared excess is bounded by a multiple of 1/j².
This file bounds the error by the total deficit. The first gap
will supply a finite upper bound on that deficit.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def portion (p : Pairs) (j : ℕ) := turn p j / (2*π)
def upper (p : Pairs) (j : ℕ) := (1-portion p j)/portion p j
def missing (U : Factor G) (F : Flash G) := U.budget F/(2*π)

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem portion_pos (j : ℕ) : 0 < portion p j := div_pos (h.phase_pos j) (by positivity)

theorem estimate (j : ℕ) : spinRatio F < upper p j := by
  rw [upper,lt_div_iff₀ (h.portion_pos j),portion,← mul_div_assoc,
    lt_sub_iff_add_lt,← add_div,div_lt_iff₀ (by positivity)]
  linarith only [h.below j]

theorem half (j : ℕ) : portion p j < 1/2 := by
  have t := (faster F).trans (h.estimate j)
  rw [upper,lt_div_iff₀ (h.portion_pos j)] at t
  linarith

theorem first_budget :
    (spinRatio F * firstTurn p)^2 + 2*(spinRatio F*firstTurn p)*missing U F ≤
      (1-firstTurn p)^2 := by
  have m := U.budget_upper F ((U.counter F).valid (lap_nonneg le_rfl 1))
  change U.extra F (U.ray F (lap 0 1)) ^ 2 + 2*U.extra F (U.ray F (lap 0 1))*U.budget F ≤
    U.bend F (U.ray F (lap 0 1)) ^ 2 at m
  rw [(h.angles 1).1,(h.angles 1).2,show turns p 1 = firstTurn p by simp [turns,firstTurn],
    Nat.cast_one] at m
  rw [missing]
  have v : 0 < 2*π := by positivity
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos v)).mp
  field_simp
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  linarith only [m]

theorem lag (j : ℕ) :
    Factor.reserve G (U.ray F (lap 0 j)) * (j*(1-portion p j)) ≤ missing U F := by
  have m := U.bend_bound F ((U.counter F).valid (lap_nonneg le_rfl j))
  change Factor.reserve G (U.ray F (lap 0 j))*U.bend F (U.ray F (lap 0 j)) ≤ U.budget F at m
  rw [(h.angles j).1] at m
  have a : turns p j ≤ j*portion p j := by
    have c : ∑ i ∈ Finset.range j, turn p i ≤ ∑ _i ∈ Finset.range j, turn p j :=
      Finset.sum_le_sum fun _ b => h.growth.monotone (Finset.mem_range.mp b).le
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at c
    rw [turns,portion,← mul_div_assoc]
    exact div_le_div_of_nonneg_right c (by positivity)
  have b : 0 ≤ Factor.reserve G (U.ray F (lap 0 j)) := sqrt_nonneg _
  rw [missing,le_div_iff₀ (by positivity)]
  linarith only [m,mul_le_mul_of_nonneg_left a (mul_nonneg b pi_pos.le)]

theorem finite_impact (j : ℕ) :
    Factor.scaledImpact G (U.ray F (lap 0 j))*(1-portion p j) < spinRatio F * portion p j := by
  have s := ((U.counter F).secant le_rfl j).2.1
  rw [Receiver.mean,lt_div_iff₀ ((U.counter F).secant le_rfl j).1,Receiver.advance] at s
  change U.ray F (lap 0 j) * (2*π + -F.ω*(U.counter F).gap 0 j) <
    (U.counter F).gap 0 j at s
  have a := F.omega_pos
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  rw [Factor.scaledImpact,portion,(h.reads j).1,spinRatio,
    div_mul_div_comm,mul_left_comm (√(G.A G.p)) F.ω,mul_div_mul_left _ _ a.ne']
  field_simp
  linarith only [s]

theorem rate_error (j : ℕ) :
    ((1-portion p j)^2-(spinRatio F*portion p j)^2)*j^2 ≤ missing U F ^ 2 := by
  let r := U.ray F (lap 0 j)
  have v : Valid G r := (U.counter F).valid (lap_nonneg le_rfl _)
  have x := (Factor.impact_range v).1
  have y : 0 ≤ Factor.reserve G r := sqrt_nonneg _
  have t : 0 ≤ 1-portion p j := by linarith [h.half j]
  have u := pow_le_pow_left₀ (mul_nonneg x t) (h.finite_impact j).le 2
  have b := pow_le_pow_left₀ (mul_nonneg y (mul_nonneg (Nat.cast_nonneg _) t)) (h.lag j) 2
  have e := congrArg (fun x => x*(1-portion p j)^2*(j:ℝ)^2) (Factor.circle v)
  linarith only [b,e,mul_le_mul_of_nonneg_right u (sq_nonneg (j:ℝ))]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
