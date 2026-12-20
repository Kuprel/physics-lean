import math.RadialEnvelope

/-!
# Signed sums of normalized products

The squared weight (1+L)² in the budget controls both the slope and
the remainder, including for signed linear combinations. The bound
L ≤ (1+L)²/4 keeps a factor of four in the first-order estimates.
-/
namespace Theory.RadialEnvelope
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.HeightProbe

/-- w is the total coefficient, x the measured value, a the first
derivative in the variable t = 1/h², and b the budget. -/
structure Budget (t w x a b : ℝ) : Prop where
  nonneg : 0 ≤ b
  slope : |a| ≤ b/4
  drift : |x-w| ≤ b/4*t
  error : |x-w-a*t| ≤ 2*b*t^2

variable {t w x a b w' x' a' b' : ℝ}

theorem Budget.add (u : Budget t w x a b) (v : Budget t w' x' a' b') :
    Budget t (w+w') (x+x') (a+a') (b+b') := by
  refine ⟨add_nonneg u.nonneg v.nonneg,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans (by linarith [u.slope,v.slope])
  · rw [show x+x'-(w+w') = x-w+(x'-w') by ring]
    exact (abs_add_le _ _).trans (by linarith [u.drift,v.drift])
  rw [show x+x'-(w+w')-(a+a')*t = x-w-a*t+(x'-w'-a'*t) by ring]
  exact (abs_add_le _ _).trans (by linarith [u.error,v.error])

theorem Budget.single {L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (h : Estimate 2 (L*t) x)
    (c : ℝ) : Budget t c (c*x) (-c*L) (|c| * (1+L)^2) := by
  have s : L ≤ (1+L)^2/4 := by nlinarith [sq_nonneg (1-L)]
  have e : L^2 ≤ (1+L)^2 := by nlinarith
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg hL]
    linarith [mul_le_mul_of_nonneg_left s (abs_nonneg c)]
  · have u : |x-1| ≤ L*t := by rw [abs_le]; constructor <;> linarith [h.lo,h.le,h.loss]
    rw [show c*x-c = c*(x-1) by ring,abs_mul]
    refine (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s ht) (abs_nonneg c)]
  have r : 0 ≤ x-1+L*t := by linarith [h.lo]
  rw [show c*x-c- -c*L*t = c*(x-1+L*t) by ring,abs_mul,abs_of_nonneg r]
  have u : x-1+L*t ≤ 2*(1+L)^2*t^2 := by
    linarith [h.hi,mul_le_mul_of_nonneg_right e (sq_nonneg t)]
  linarith [mul_le_mul_of_nonneg_left u (abs_nonneg c)]

theorem loss_nn (s : Term) : 0 ≤ s.loss := by
  unfold Term.loss Window.loss
  positivity

theorem list_budget (l : List Term) (h : ℝ) :
    Budget (1/h^2) (l.map Term.coeff).sum
      (l.map (fun s => s.coeff * (s.a.value h*s.b.value h*s.c.value h))).sum
      (l.map (fun s => -s.coeff*s.loss)).sum
      (l.map (fun s => |s.coeff| * (1+s.loss)^2)).sum := by
  induction l with
  | nil => constructor <;> simp
  | cons s l ih =>
    have e := term_estimate s h
    rw [div_eq_mul_one_div s.loss] at e
    exact (Budget.single (by positivity) (loss_nn s) e s.coeff).add ih

theorem product (p : Product) (h : ℝ) :
    Budget (1/h^2) 1 (p.value h) p.slope p.budget := by
  have e := list_budget p.terms h
  rw [p.balanced] at e
  exact e

end
end Theory.RadialEnvelope
