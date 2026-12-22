import math.D3TwoPowers
import math.DropletAffineComparison
import math.DropletVacancyComparison

/-!
# Checking the last possible and first impossible ranks

Every one-position reading with monomial charge states and a single
quadratic multiplier satisfies the same order. The projected vacancy
agrees with the matrix through the reversal.
-/
namespace VacancyOrder
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea SmallCharge FiniteRank

theorem last :
    Fits 25 ∧ ‖extremal 25 5 2‖^2 = 5005/14624 ∧
      ‖extremal 25 6 2‖^2 = 23387/68582 := by
  refine ⟨(fits_iff (by decide)).mpr le_rfl,?_⟩
  rw [squared (by decide : 5 ≤ 25) (by decide) le_rfl,
    squared (by decide : 6 ≤ 25) (by decide) le_rfl]
  norm_num [strength,dressing,quadratic_light (by decide : 2 ≤ 25),retained,term,
    Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial]

theorem first :
    ¬ Fits 26 ∧ ‖Vacancy.reading 26 5 2‖^2 = 2277/6575 ∧
      ‖Vacancy.reading 26 6 2‖^2 = 5182947/14943725 := by
  refine ⟨mt (fits_iff (by decide)).mp (by decide),?_⟩
  rw [vacancy_exact (by decide : 5 ≤ 26) (by decide : 2 ≤ 5) le_rfl,
    vacancy_exact (by decide : 6 ≤ 26) (by decide : 2 ≤ 6) le_rfl,
    squared (by decide : 5 ≤ 26) (by decide) le_rfl,
    squared (by decide : 6 ≤ 26) (by decide) le_rfl]
  norm_num [strength,dressing,quadratic_light (by decide : 2 ≤ 26),retained,term,
    Finset.sum_range_succ,Nat.ascFactorial,Nat.factorial]

theorem exceeds {N : ℕ} (h : 26 ≤ N) :
    ¬ Fits N ∧ ‖Vacancy.reading N 5 2‖^2 < ‖Vacancy.reading N 6 2‖^2 := by
  have d : 6 ≤ N := by omega
  rw [fits_iff d,vacancy_exact (by omega : 5 ≤ N) (by decide : 2 ≤ 5) le_rfl,
    vacancy_exact d (by decide : 2 ≤ 6) le_rfl]
  exact ⟨by omega,(reversal d).1.mpr h⟩

#print axioms SingleCoordinate.ordered
#print axioms SingleCoordinate.restriction
#print axioms SingleCoordinate.realization
#print axioms reversal
#print axioms impossible
#print axioms fits_iff
#print axioms last
#print axioms first
#print axioms exceeds

end
end VacancyOrder
