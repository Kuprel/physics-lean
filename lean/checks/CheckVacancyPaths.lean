import math.DropletVacancyCancel

/-! # A prediction for two paths without importing the matrix states -/
namespace VacancyPaths
noncomputable section
set_option autoImplicit false
open Theory.Droplet

theorem direct : ‖Vacancy.sequence 4 4 [4]‖^2 = 961/3649 := by
  have a : Vacancy.harmonic 4 4 = ((-155/64:ℝ):ℂ) := by
    norm_num [Vacancy.harmonic,Vacancy.offset]
  rw [Vacancy.sequence_power le_rfl (by decide) (by simp)]
  simp only [Vacancy.response,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.sum_cons,List.sum_nil,add_zero,mul_one,a,Vacancy.unit]
  rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,div_pow,
    sq_abs,sq_abs,Real.sq_sqrt (Cell.positive (by decide) le_rfl).le,Cell.fourth_centered le_rfl]
  norm_num [Vacancy.weight,Vacancy.shift,Vacancy.raw,Finset.sum_range_succ,Nat.factorial]

theorem split : ‖Vacancy.sequence 4 4 [2,2]‖^2 = 10/123 := by
  rw [Vacancy.split_power le_rfl le_rfl,direct]
  norm_num [Vacancy.quotient]

theorem relative : Vacancy.relative 4 ^ 2 = 890/2883 := by
  rw [Vacancy.relative_sq le_rfl]
  norm_num [Vacancy.quotient]

#print axioms Vacancy.cascade_column
#print axioms Vacancy.sequence_eq
#print axioms Vacancy.same_total
#print axioms Cell.fourth_centered
#print axioms Vacancy.split
#print axioms Vacancy.relative_lt
#print axioms Vacancy.cancel_limit
#print axioms direct
#print axioms split
#print axioms relative

end
end VacancyPaths
