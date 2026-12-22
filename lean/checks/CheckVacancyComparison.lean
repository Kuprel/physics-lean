import math.DropletVacancyComparison
import math.DropletAffineComparison

/-! # Finite-rank comparison at every allowed charge and order -/
namespace VacancyComparison
noncomputable section
set_option autoImplicit false
open Theory.Giant.Sea Theory.Droplet FiniteRank

theorem exact_and_realized (N : ℕ) (n : 2 ≤ N) :
    Vacancy.Isometric (Vacancy.project N) ∧
    Cell.Model N (Cell.filled N) (Cell.mode N) ∧
    ∀ k ≤ N, ∀ q ≤ k, 2 ≤ q →
      Vacancy.reading N k q = extremal N k q ∧
      (Vacancy.reading N k q = 0 ↔ k-q = 1) :=
  ⟨Vacancy.isometric (by omega),Cell.realization n,fun _ h _ d u =>
    ⟨vacancy_exact h d u,vacancy_zero h d u⟩⟩

theorem separated_charges :
    ‖Vacancy.reading 8 4 2‖^2 = ‖extremal 8 4 2‖^2 ∧
    ‖Vacancy.reading 8 6 2‖^2 = ‖extremal 8 6 2‖^2 ∧
    ‖extremal 8 4 2‖^2 = 270/889 ∧ ‖extremal 8 6 2‖^2 = 10287/107401 := by
  rw [vacancy_exact (by decide : 4 ≤ 8) (by decide : 2 ≤ 4) le_rfl,
    vacancy_exact (by decide : 6 ≤ 8) (by decide : 2 ≤ 6) le_rfl,
    squared (by decide : 4 ≤ 8) (by decide : 2 ≤ 4) le_rfl,
    squared (by decide : 6 ≤ 8) (by decide : 2 ≤ 6) le_rfl]
  norm_num [strength,dressing,quadratic_light (by decide : 2 ≤ 8),retained,term,
    Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial]

#print axioms vacancy_weight
#print axioms vacancy_phase
#print axioms vacancy_magnitude
#print axioms vacancy_exact
#print axioms vacancy_universal
#print axioms vacancy_zero
#print axioms exact_and_realized
#print axioms separated_charges

end
end VacancyComparison
