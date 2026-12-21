import math.JointShellDensityOrder

/-!
# The optimal local inequality from stress conservation

The weights of the two measures are relative to their sum. Their
singular parts and atoms are included. Work simultaneously with a
countable dense family of coefficients before optimizing.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D B A : Data X} {L : ℝ}

def Conservation (D B : Data X) := ∀ l : ℝ, ∃ A, WardBalance D B A l

def tracePart (D B : Data X) (y : ℝ × ℝ) := (D.pairs.rnDeriv (base D B) y).toReal

def energyPart (D B : Data X) (y : ℝ × ℝ) := (B.pairs.rnDeriv (base D B) y).toReal

theorem WardBalance.local_bound (q : WardBalance D B A L) :
    ∀ᵐ y ∂base D B, 2*L^2*(y.2^2-y.1^2)*tracePart D B y ≤
      3*y.1^2*tracePart D B y + 3*L^4*y.1^2*energyPart D B y := by
  let := D.pairs_supported.finite
  let := B.pairs_supported.finite
  filter_upwards [q.weight_bound,D.pairs.rnDeriv_lt_top (base D B),
    B.pairs.rnDeriv_lt_top (base D B)] with y e i j
  apply le_of_mul_le_mul_right _ (exp_pos (-y.2))
  simp only [Pi.add_apply,Pi.mul_apply,weighted] at e
  have w := ENNReal.toReal_mono (by finiteness) e
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at w
  unfold tracePart energyPart
  linarith only [w]

theorem optimize {x k f g : ℝ} (p : 0 ≤ x) (a : 0 ≤ k) (z : 0 ≤ g)
    (d : ∀ t : ℝ, 2*t^2*k*f ≤ 3*x*f + 3*t^4*x*g) :
    k^2*f ≤ 9*x^2*g := by
  rcases a.eq_or_lt with e|u
  · rw [← e,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  rcases p.eq_or_lt with e|v
  · subst x
    have w := d 1
    have z' : f ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [w] : k*f ≤ 0) u
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) z'
  have w := d (√(3*x/k))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (by positivity)] at w
  field_simp at w
  linarith only [w]

theorem Conservation.local_bound (h : Conservation D B) :
    ∀ᵐ y ∂base D B, (y.2^2-y.1^2)^2*tracePart D B y ≤
      9*(y.1^2)^2*energyPart D B y := by
  have i : ∀ᵐ y ∂base D B, ∀ q : ℚ, 2*(q:ℝ)^2*(y.2^2-y.1^2)*tracePart D B y ≤
      3*y.1^2*tracePart D B y + 3*(q:ℝ)^4*y.1^2*energyPart D B y :=
    ae_all_iff.mpr fun q => (h q).choose_spec.local_bound
  have j : ∀ᵐ y ∂base D B, 0 ≤ y.1 ∧ y.1 ≤ y.2 :=
    ae_add_measure_iff.mpr ⟨D.pairs_supported.cone,B.pairs_supported.cone⟩
  filter_upwards [i,j] with y u v
  refine optimize (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ v.1 v.2 2))
    ENNReal.toReal_nonneg (fun t => ?_)
  refine Rat.denseRange_cast.induction_on t ?_ u
  exact isClosed_le (by fun_prop) (by fun_prop)

end
end Theory.JointShell
