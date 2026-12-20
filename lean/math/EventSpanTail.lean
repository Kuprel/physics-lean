import math.EventPhasePrecision

/-!
# An error bound for the total deficit from a finite phase sum

Use turns throughout. Subtract the lag estimated with the last
phase from the infinite-ray result. Two nonnegative terms remain.
The action inequality controls one and the squared rate estimate
controls the other. Their sum decays at least as fast as 1/j.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def deficitAt (p : Pairs) (j : ℕ) (m : ℝ) := (j:ℝ) - (1+m)*turns p j
def approximation (p : Pairs) (j : ℕ) := deficitAt p j (upper p j)

namespace Tail
variable (h : Recorded p U F 0)
include h

theorem order (j : ℕ) :
    j * firstTurn p ≤ turns p j ∧ turns p j ≤ j * portion p j := by
  have a : ∑ _i ∈ Finset.range j, turn p 0 ≤ ∑ i ∈ Finset.range j, turn p i :=
    Finset.sum_le_sum fun _ _ => h.growth.monotone (Nat.zero_le _)
  have b : ∑ i ∈ Finset.range j, turn p i ≤ ∑ _i ∈ Finset.range j, turn p j :=
    Finset.sum_le_sum fun _ w => h.growth.monotone (Finset.mem_range.mp w).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a b
  rw [turns,firstTurn,portion,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right a (by positivity),div_le_div_of_nonneg_right b (by positivity)⟩

theorem covered (j : ℕ) :
    0 ≤ approximation p j ∧ approximation p j ≤ deficitAt p j (spinRatio F) ∧
      deficitAt p j (spinRatio F) < missing U F := by
  have y := h.portion_pos j
  have d := order h j
  have x : 0 < firstTurn p := h.portion_pos 0
  have c := h.under j
  rw [h.measured,h.partial_eq] at c
  have f : 1+upper p j = 1 / portion p j := by rw [upper]; field_simp; ring
  refine ⟨?_,?_,?_⟩
  · rw [approximation,deficitAt,f,one_div,inv_mul_eq_div,sub_nonneg,div_le_iff₀ y]
    exact d.2
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (add_le_add_right (h.estimate j).le 1) ((mul_nonneg (Nat.cast_nonneg j) x.le).trans d.1)) _
  · rw [missing,Factor.budget,lt_div_iff₀ (by positivity),deficitAt,mul_comm]
    exact c

theorem optical (j : ℕ) :
    2*(spinRatio F*turns p j)*(missing U F-deficitAt p j (spinRatio F)) ≤
      deficitAt p j (spinRatio F)^2 := by
  have m := U.budget_upper F ((U.counter F).valid (lap_nonneg le_rfl j))
  change U.extra F (U.ray F (lap 0 j)) ^ 2 + 2*U.extra F (U.ray F (lap 0 j))*U.budget F ≤
    U.bend F (U.ray F (lap 0 j)) ^ 2 at m
  rw [(h.angles j).1,(h.angles j).2] at m
  have v : 0 < 2*π := by positivity
  have e : U.budget F = (2*π)*missing U F :=
    (mul_div_cancel₀ _ v.ne').symm
  rw [e] at m
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos v)).mp
  rw [deficitAt]
  linarith only [m]

theorem rate (j : ℕ) :
    2*(spinRatio F*turns p j)*(deficitAt p j (spinRatio F)-approximation p j) ≤
      missing U F^2 := by
  have x : 0 < firstTurn p := h.portion_pos 0
  have a := order h j
  have d := h.estimate j
  have t := zero_lt_one.trans (faster F)
  have b : 0 ≤ turns p j := (mul_nonneg (Nat.cast_nonneg _) x.le).trans a.1
  have y := pow_le_pow_left₀ b a.2 2
  have n := sub_nonneg.mpr (pow_le_pow_left₀ t.le d.le 2)
  have q := mul_le_mul_of_nonneg_left y n
  rw [mul_comm (j:ℝ) (portion p j)] at q
  have k := q.trans (h.sharper j)
  unfold approximation deficitAt
  linarith only [k,sq_nonneg ((upper p j-spinRatio F)*turns p j)]

theorem error (j : ℕ) :
    spinRatio F*turns p j*(missing U F-approximation p j) ≤ missing U F ^ 2 := by
  obtain ⟨a,b,c⟩ := covered h j
  linarith only [optical h j,rate h j,pow_le_pow_left₀ (a.trans b) c.le 2]

end Tail

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
