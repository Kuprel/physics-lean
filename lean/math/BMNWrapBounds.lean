import math.BMNWrapRational

/-!
# Two discrete antiderivatives giving rigorous bounds on the charge tail
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

/-- Write x = q²-1. All comparisons below reduce to polynomials on x ≥ 0. -/
def num (x : ℝ) :=
  1240029*x^9 + 7833834*x^8 + 20909907*x^7 + 30420441*x^6 + 25854714*x^5 +
  12740490*x^4 + 3489345*x^3 + 672732*x^2 + 228699*x + 55277

def den (x : ℝ) := (3*x+4)*(9*x^2+6*x+13)*(9*x^2+15*x+7)^4

def below (x : ℝ) :=
  2016*x^6 - 2720*x^5 - 1152*x^4 + 166432*x^3/27 - 149014784*x^2/135 -
    380918272*x/135 - 1646614528/945

def above (x : ℝ) :=
  2016*x^7 - 2720*x^6 - 1152*x^5 + 166432*x^4/27 - 382592*x^3/81 +
    3308559104*x^2/405 + 7760247808*x/315 + 7122102272/405

theorem below_lt {x : ℝ} (h : 0 ≤ x) :
    below x * den x < 288*(x+1)*x^7*num x := by
  rw [← sub_pos]
  unfold below den num
  ring_nf
  positivity

theorem above_gt {x : ℝ} (h : 0 ≤ x) :
    288*(x+1)*x^8*num x < above x * den x := by
  rw [← sub_pos]
  unfold above den num
  ring_nf
  positivity

variable {q : ℝ}

theorem short_step (hq : 1 < q) :
    shortBound (q-1)-shortBound q = below (q^2-1)/(q^7*(q^2-1)^7) := by
  have h := sub_pos.mpr hq
  have p : 0 < q := by linarith
  rw [shortBound,shortBound,sub_add_cancel,show q^2-1 = (q-1)*(q+1) by ring]
  field_simp
  unfold below
  ring

theorem long_step (hq : 1 < q) :
    longBound (q-1)-longBound q = above (q^2-1)/(q^7*(q^2-1)^8) := by
  have h := sub_pos.mpr hq
  have p : 0 < q := by linarith
  rw [longBound,longBound,sub_add_cancel,add_sub_add_comm,short_step hq,
    show q^2-1 = (q-1)*(q+1) by ring]
  field_simp
  unfold above below
  ring

theorem sandwich (hq : 1 < q) :
    shortBound (q-1)-shortBound q < magnitude q ∧
      magnitude q < longBound (q-1)-longBound q := by
  have p : 0 < q := by linarith
  have k : 0 < q^2-1 := by nlinarith
  have d : 0 < den (q^2-1) := by unfold den; positivity
  rw [long_step hq,short_step hq,magnitude,
    show numerator q = num (q^2-1) by unfold numerator num; ring,
    show denominator q = den (q^2-1) by unfold denominator depth joint den; ring]
  have a := below_lt k.le
  have b := above_gt k.le
  rw [sub_add_cancel] at a b
  constructor
  · field_simp
    exact a.trans_eq (by ring)
  field_simp
  rw [mul_comm (den _)]
  apply lt_of_eq_of_lt _ b
  ring

end
end Theory.PlaneWave.Wrapping
