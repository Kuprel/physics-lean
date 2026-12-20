import math.MinorWords
import math.DropletVacancyWords

/-!
# Compare the two calculations before fixing the light trace norm

The determinant calculation and the single empty orbital calculation
use different charge state norms. The factorial change of coordinates
cancels precisely against the entire string of trace contractions.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open Droplet CompletedFock

variable {N k q : ℕ} {w : List ℕ}

theorem fraction_eq (h : k ≤ N) :
    Vacancy.weight N k = ((N-k).factorial:ℝ) * fraction N k := by
  rw [Vacancy.formula h,fraction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have e := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ N-k+r)
  rw [Nat.add_sub_cancel_right] at e
  rw [Vacancy.term,← e,Nat.cast_mul,Nat.cast_mul,neg_pow ((N:ℝ)⁻¹),inv_pow]
  have p : (r.factorial:ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem weight_eq (h : k ≤ N) :
    Real.sqrt (N.factorial:ℝ) * Real.sqrt (Vacancy.weight N k) =
      ((N-k).factorial:ℝ) * Real.sqrt (mass N k) := by
  have t : (N.factorial:ℝ) * Vacancy.weight N k =
      ((N-k).factorial:ℝ)^2 * mass N k := by
    rw [fraction_eq h,mass,← Nat.factorial_mul_descFactorial h,Nat.cast_mul]
    ring
  rw [← Real.sqrt_mul (by positivity),t,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem relative (h : k ≤ N) (d : q ≤ k) :
    Real.sqrt (Vacancy.weight N (k-q)) / Real.sqrt (Vacancy.weight N k) =
    ((N-k+1).ascFactorial q:ℝ) * Real.sqrt (mass N (k-q)) / Real.sqrt (mass N k) := by
  rw [← mul_div_mul_left _ _ (by positivity : Real.sqrt (N.factorial:ℝ) ≠ 0),
    weight_eq (by omega : k-q ≤ N),weight_eq h,show N-(k-q) = N-k+q by omega,
    ← Nat.factorial_mul_ascFactorial,Nat.cast_mul,mul_assoc]
  exact mul_div_mul_left _ _ (by positivity)

theorem sign_eq (N q : ℕ) : sign N q = Vacancy.harmonic N q := by
  rw [sign,Vacancy.harmonic,sub_eq_add_neg (shiftUnit N) 1]
  rfl

theorem calibrated (n : 0 < N) (h : k ≤ N) (d : w.sum ≤ k)
    (u : ∀ j ∈ w, 2 ≤ j)
    (v : ∀ j ∈ w, ‖embed (probe N j)‖^2 = Cell.centered N j) :
    reading N k w = Vacancy.sequence N k w := by
  have e : (scale N w:ℂ) = (w.map (Vacancy.unit N)).prod := by
    change Complex.ofRealHom (scale N w) = _
    rw [scale,map_list_prod,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j b
    rw [Vacancy.unit,← v j b,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [reading_eq n h d,Vacancy.sequence_eq h d u,relative h d,Vacancy.response,e,
    factors,show sign N = Vacancy.harmonic N from funext (sign_eq N)]

end
end Theory.MatrixOscillator.Minor
