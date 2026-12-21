import math.BernsteinWalk

/-!
# Controlling the error of the binomial average

The second moment about a target point splits into the squared
distance of the mean from the target and the variance. Continuity
at the target and boundedness on the positive half-line suffice.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology WilsonHankel

variable {F : ℝ → ℝ} {f : ℕ → ℝ} {t q h y C ε : ℝ}

def spread (t q h : ℝ) (n i : ℕ) :=
  (i*h + n*(1-q)*h - t)^2 + n*q*(1-q)*h^2

theorem spread_step (t q h : ℝ) (n i : ℕ) :
    q*spread t q h n i+(1-q)*spread t q h n (i+1) = spread t q h (n+1) i := by
  unfold spread
  push_cast
  ring

theorem walk_error (p : 0 ≤ q) (r : q ≤ 1)
    (u : ∀ i : ℕ, |f i-y| ≤ ε + C*((i:ℝ)*h-t)^2) (n i : ℕ) :
    |walkValue f q n i - y| ≤ ε + C * spread t q h n i := by
  induction n generalizing i with
  | zero => simpa [walkValue,spread] using u i
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (ih i) p
    have b := mul_le_mul_of_nonneg_left (ih (i+1)) (sub_nonneg.mpr r)
    rw [walkValue,show q*walkValue f q n i+(1-q)*walkValue f q n (i+1)-y =
      q*(walkValue f q n i-y) + (1-q)*(walkValue f q n (i+1)-y) by ring,
      ← spread_step]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr r)]
    linarith only [a,b]

theorem quadratic_error (c : ContinuousAt F t) (p : 0 ≤ t)
    {B : ℝ} (b : ∀ x, 0 ≤ x → |F x| ≤ B) (e : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |F x - F t| ≤ ε + C*(x-t)^2 := by
  obtain ⟨δ,d,u⟩ := Metric.continuousAt_iff.mp c ε e
  have b₀ := (abs_nonneg _).trans (b t p)
  refine ⟨2*B/δ^2,fun x v => ?_⟩
  rcases lt_or_ge (dist x t) δ with l|l
  · have a := u l
    rw [Real.dist_eq] at a
    exact a.le.trans (le_add_of_nonneg_right (by positivity))
  rw [Real.dist_eq] at l
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le l 2)
    (by positivity : 0 ≤ 2*B/δ^2)
  rw [sq_abs,div_mul_cancel₀ _ (by positivity)] at a
  linarith only [a,e,abs_sub (F x) (F t),b x v,b t p]

end
end Theory.LaplaceTests
