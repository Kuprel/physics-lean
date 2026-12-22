import math.D3VacancyCancel

/-! # Direct matrix overlap, simultaneous insertions and interference -/
namespace VacancyWords
noncomputable section
set_option autoImplicit false
open Theory.MatrixOscillator Theory.Giant.Sea.FiniteRank Theory.Droplet

theorem direct : ‖Minor.reading 4 4 [4]‖^2 = 961/3649 := by
  rw [Minor.reading_eq (by decide) le_rfl (by decide)]
  have a : Minor.sign 4 4 = ((-155/64:ℝ):ℂ) := by
    norm_num [Minor.sign,Minor.shiftUnit]
  simp only [Minor.factors,Minor.scale,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one,a]
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,div_pow,sq_abs,sq_abs,sq_abs,
    light_scale (by decide),Cell.fourth_centered le_rfl]
  simp only [div_pow,mul_pow]
  have x : Minor.mass 4 0 = 1 := by norm_num [Minor.mass,Minor.fraction,Finset.sum_range_succ]
  have y : Minor.mass 4 4 = 615/32 := by
    norm_num [Minor.mass,Minor.fraction,Finset.sum_range_succ,Nat.choose,Nat.descFactorial]
  rw [y,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 615/32)]
  norm_num [x,Nat.ascFactorial]

theorem split : ‖Minor.reading 4 4 [2,2]‖^2 = 10/123 := by
  have e := double_ratio (N := 4) le_rfl le_rfl (by decide)
  rw [direct] at e
  norm_num [Vacancy.quotient] at e
  linarith

#print axioms Minor.raw_exchange
#print axioms Minor.project_left
#print axioms Minor.column_norm
#print axioms Minor.three_point
#print axioms Minor.numerator
#print axioms Minor.reading_eq
#print axioms Minor.calibrated
#print axioms sequence_exact
#print axioms single_exact
#print axioms double_ratio
#print axioms combined_range
#print axioms combined_limit
#print axioms direct
#print axioms split

end
end VacancyWords
