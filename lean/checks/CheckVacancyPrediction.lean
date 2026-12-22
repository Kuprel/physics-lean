import math.DropletVacancySignal

/-!
# Finite predictions before importing the matrix transition

The rank-eight pair tests half and three-quarters charge with
the same harmonic. The rank-six example uses an odd harmonic.
-/
namespace VacancyPrediction
noncomputable section
set_option autoImplicit false
open Theory.Droplet

theorem evaluate {N k q : ℕ} {c : ℝ} (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q)
    (v : Vacancy.harmonic N q = (c:ℂ)) :
    ‖Vacancy.reading N k q‖^2 = c^2 *
      (Vacancy.weight N (k-q) / (Vacancy.weight N k * Cell.centered N q)) := by
  rw [Vacancy.reading_eq h d u,v,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs,Vacancy.magnitude_sq h d u]

theorem four : ‖Vacancy.reading 4 4 2‖^2 = 10/123 := by
  rw [evaluate (c := -5/4) le_rfl (by decide) le_rfl
    (by norm_num [Vacancy.harmonic,Vacancy.offset]),Cell.second_centered (by decide)]
  norm_num [Vacancy.weight,Vacancy.shift,Vacancy.raw,Finset.sum_range_succ,Nat.factorial]

theorem two_charges :
    ‖Vacancy.reading 8 4 2‖^2 = 270/889 ∧
    ‖Vacancy.reading 8 6 2‖^2 = 10287/107401 := by
  have a : Vacancy.harmonic 8 2 = ((-9/8:ℝ):ℂ) := by
    norm_num [Vacancy.harmonic,Vacancy.offset]
  rw [evaluate (by decide) (by decide) le_rfl a,evaluate (by decide) (by decide) le_rfl a,
    Cell.second_centered (by decide)]
  norm_num [Vacancy.weight,Vacancy.shift,Vacancy.raw,Finset.sum_range_succ,Nat.factorial]

theorem third : ‖Vacancy.reading 6 6 3‖^2 = 448/28565 := by
  rw [evaluate (c := 14/9) le_rfl (by decide) (by decide)
    (by norm_num [Vacancy.harmonic,Vacancy.offset])]
  have b : Cell.centered 6 3 = 560 := by
    simp only [Cell.center_formula,Cell.shift_choose]
    norm_num [Cell.lowerTrace,Finset.sum_range_succ,Nat.descFactorial,Nat.choose,Nat.factorial]
  rw [b]
  norm_num [Vacancy.weight,Vacancy.shift,Vacancy.raw,Finset.sum_range_succ,Nat.factorial]

#print axioms Vacancy.occupied
#print axioms Vacancy.derivative_action
#print axioms Vacancy.jump_state
#print axioms Vacancy.weight_positive
#print axioms Vacancy.weight_one
#print axioms Vacancy.preserves_iff
#print axioms Vacancy.survives
#print axioms Vacancy.isometric
#print axioms Vacancy.as_shift
#print axioms Vacancy.multiplication
#print axioms Vacancy.descends
#print axioms Vacancy.selection
#print axioms Vacancy.reading_eq
#print axioms Vacancy.unique
#print axioms four
#print axioms two_charges
#print axioms third

end
end VacancyPrediction
