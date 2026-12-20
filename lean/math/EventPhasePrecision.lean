import math.EventPhaseRate

/-!
# A quantitative stopping rule using two measured ratios

x is the first phase in turns. The gap j supplies the estimate.
The squared rate error is at most (1-2x)²/(4x⁴ j²), even without
the probabilities at the intervening gates. A tighter estimate
retains the later phase and the guess for the true ratio.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics

def allowance (p : Pairs) := (1-2*firstTurn p)^2/(4*firstTurn p ^ 4)
def floorSq (p : Pairs) (j : ℕ) := upper p j ^ 2 - allowance p/(j:ℝ)^2

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

theorem nonneg (U : Factor G) (F : Flash G) : 0 ≤ missing U F :=
  div_nonneg (U.budget_nonneg F) (by positivity)

namespace Recorded
variable (h : Recorded p U F 0)
include h

theorem spends : 2*firstTurn p * missing U F ≤ 1-2*firstTurn p := by
  have x : 0 < firstTurn p := h.portion_pos 0
  have y : firstTurn p ≤ spinRatio F * firstTurn p := le_mul_of_one_le_left x.le (faster _).le
  have m := mul_le_mul_of_nonneg_right y (nonneg U F)
  linarith only [m,h.first_budget,pow_le_pow_left₀ x.le y 2]

theorem sharper (j : ℕ) :
    (upper p j ^ 2 - spinRatio F ^ 2) * (portion p j*j)^2 ≤ missing U F ^ 2 := by
  rw [upper,div_pow,sub_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _
    (pow_ne_zero 2 (h.portion_pos j).ne')]
  linarith only [h.rate_error j]

theorem interval {j : ℕ} (w : 0 < j) :
    floorSq p j ≤ spinRatio F ^ 2 ∧ spinRatio F ^ 2 < upper p j ^ 2 := by
  have x : 0 < firstTurn p := h.portion_pos 0
  have a := pow_lt_pow_left₀ (h.estimate j) (zero_lt_one.trans (faster _)).le (show 2 ≠ 0 by decide)
  refine ⟨?_,a⟩
  have b : firstTurn p ≤ portion p j :=
    div_le_div_of_nonneg_right (h.growth.monotone (Nat.zero_le _)) (by positivity)
  have c := pow_le_pow_left₀ (mul_nonneg x.le (Nat.cast_nonneg j))
    (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg j)) 2
  have k := (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr a.le)).trans (h.sharper j)
  have y := nonneg U F
  have l := pow_le_pow_left₀ (by positivity) h.spends 2
  rw [floorSq,sub_le_comm,allowance,div_div,le_div_iff₀ (by positivity)]
  linarith only [l,mul_le_mul_of_nonneg_left k (sq_nonneg (2*firstTurn p))]

theorem certified (ε : ℝ) {j : ℕ} (w : 0 < j) (v : allowance p ≤ ε*(j:ℝ)^2) :
    0 < upper p j ^ 2 - spinRatio F ^ 2 ∧ upper p j ^ 2 - spinRatio F ^ 2 ≤ ε := by
  obtain ⟨b,a⟩ := h.interval w
  rw [floorSq,sub_le_comm] at b
  exact ⟨sub_pos.mpr a,b.trans ((div_le_iff₀ (by positivity : 0 < (j:ℝ)^2)).mpr v)⟩

theorem stopping {ε : ℝ} (b : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∀ n ≥ j, 0 < upper p n ^ 2 - spinRatio F ^ 2 ∧
      upper p n ^ 2 - spinRatio F ^ 2 ≤ ε := by
  obtain ⟨j,w⟩ := exists_nat_gt (√(allowance p/ε))
  have c : (0:ℝ) < j := (sqrt_nonneg _).trans_lt w
  have a : 0 < j := by exact_mod_cast c
  refine ⟨j,a,fun n d => h.certified ε (a.trans_le d) ?_⟩
  have m := w.le.trans (Nat.cast_le.mpr d)
  rw [mul_comm ε,← div_le_iff₀ b]
  have k : 0 ≤ allowance p := by unfold allowance; positivity
  exact le_trans (sq_sqrt (div_nonneg k b.le)).ge (pow_le_pow_left₀ (sqrt_nonneg _) m 2)

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
