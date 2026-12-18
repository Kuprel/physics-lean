import math.PressureSlope

/-!
# The same supporting line for energy traces and correlation sums

The weights can be multiplicities, squared overlaps or products of the
two. Convergence at two nearby inverse temperatures supplies the first
moment even when the levels are not bounded on either side.
-/

namespace Theory.LaplacePressure
noncomputable section
open Real Filter Topology Set PressureSlope

variable {ι : Type*} {w E : ι → ℝ} {p : ℝ → ℝ} {x y : ℝ}

def term (w E : ι → ℝ) (x : ℝ) (i : ι) := w i * exp (-x * E i)

/-- The pressure is the logarithm of a positive convergent sum. -/
structure Data (w E : ι → ℝ) (p : ℝ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  sum : ∀ x, 0 < x → HasSum (term w E x) (exp (p x))

def mean (w E : ι → ℝ) (x : ℝ) :=
  (∑' i, E i * term w E x i) / (∑' i, term w E x i)

theorem shift (w E : ι → ℝ) (x y : ℝ) (i : ι) :
    term w E y i = term w E x i * exp (-(y-x)*E i) := by
  rw [term,term,mul_assoc,← exp_add]
  congr 2
  ring

theorem Data.first (h : Data w E p) (hx : 0 < x) :
    Summable (fun i => E i * term w E x i) := by
  have ha : 0 < x/2 := by positivity
  apply Summable.of_norm_bounded (((h.sum _ ha).summable.add
    (h.sum (x+x/2) (by positivity)).summable).div_const (x/2))
  intro i
  have hi : 0 ≤ term w E x i := mul_nonneg (h.nonneg _) (exp_pos _).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hi,le_div_iff₀ ha]
  change _ ≤ term w E (x/2) i + term w E (x+x/2) i
  rw [shift w E x (x/2),shift w E x (x+x/2),← mul_add]
  rw [mul_comm |E i|,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hi
  rcases le_total 0 (E i) with he|he
  · rw [abs_of_nonneg he]
    linarith [add_one_le_exp (-(x/2-x)*E i),exp_pos (-(x+x/2-x)*E i)]
  · rw [abs_of_nonpos he]
    linarith [add_one_le_exp (-(x+x/2-x)*E i),exp_pos (-(x/2-x)*E i)]

theorem Data.moment (h : Data w E p) (hx : 0 < x) :
    HasSum (fun i => E i * term w E x i) (mean w E x * exp (p x)) := by
  rw [mean,(h.sum _ hx).tsum_eq,div_mul_cancel₀ _ (exp_pos _).ne']
  exact (h.first hx).hasSum

/-- Center the exponent at the measured mean. The linear term then sums
to zero. This is valid for unequal weights and an infinite spectrum. -/
theorem Data.support (h : Data w E p) (hx : 0 < x) :
    Supports (Ioi 0) p x (-mean w E x) := by
  intro y hy
  let e := mean w E x
  let a := (y-x)*e
  have bound (i : ι) :
      (a+1)*term w E x i + (-(y-x))*(E i * term w E x i) ≤ exp a * term w E y i := by
    rw [shift w E x y]
    have u := mul_le_mul_of_nonneg_right (add_one_le_exp (a + -(y-x)*E i))
      (show 0 ≤ term w E x i from mul_nonneg (h.nonneg _) (exp_pos _).le)
    rw [exp_add] at u
    linarith
  have v := hasSum_le bound (((h.sum _ hx).mul_left (a+1)).add
    ((h.moment hx).mul_left (-(y-x)))) ((h.sum y hy).mul_left (exp a))
  have l : exp (p x) ≤ exp (a + p y) := by
    rw [exp_add]
    dsimp [a,e] at v ⊢
    linarith
  have := exp_le_exp.mp l
  dsimp [a,e] at this
  linarith

end
end Theory.LaplacePressure
