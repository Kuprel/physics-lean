import math.LaplaceClosure
import math.WilsonExtrapolation

/-!
# From nonnegative forward differences to exponential tests

Average the values of a sequence after n steps. Each step stays
put with weight q and moves one site with weight 1−q. When q is a
decaying exponential, iteration produces a positive combination
of exponentials if all signed differences of the input are
nonnegative.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Set Filter Topology WilsonHankel

variable {F G : ℝ → ℝ} {f : ℕ → ℝ}

theorem Positive.plus (p : Positive F) (r : Positive G) : Positive (fun t => F t + G t) := by
  intro ι s t a u h
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_nonneg (p s t a u h) (r s t a u h)

theorem Positive.shift_energy (p : Positive F) {d : ℝ} (b : 0 ≤ d) :
    Positive (fun t => exp (-t*d)*F t) := by
  intro ι s t a u h
  simp only [← mul_assoc]
  apply p s t (fun i => a i * exp (-t i*d)) u
  intro E q
  simpa only [mul_add,Real.exp_add,← mul_assoc] using h (d+E) (add_nonneg b q)

theorem positive_const {c : ℝ} (p : 0 ≤ c) : Positive (fun _ => c) := by
  intro ι s t a _ h
  have k := h 0 le_rfl
  simp only [mul_zero,exp_zero,mul_one] at k
  rw [← Finset.sum_mul]
  exact mul_nonneg k p

def walkValue (f : ℕ → ℝ) (q : ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n+1, i => q*walkValue f q n i+(1-q)*walkValue f q n (i+1)

theorem walk_difference (f : ℕ → ℝ) (q : ℝ) (n k i : ℕ) :
    walkValue (dropAt f k) q n i - walkValue (dropAt f k) q n (i+1) =
      walkValue (dropAt f (k+1)) q n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [walkValue,← ih]
    ring

theorem walk_positive (u : AllDrops f) {d : ℝ} (b : 0 ≤ d) (n k i : ℕ) :
    Positive (fun t => walkValue (dropAt f k) (exp (-t*d)) n i) := by
  induction n generalizing k i with
  | zero => exact positive_const (u k i)
  | succ n ih =>
    refine ((ih k (i+1)).plus ((ih (k+1) i).shift_energy b)).congr ?_
    intro t _
    rw [walkValue,← walk_difference]
    ring

end
end Theory.LaplaceTests
