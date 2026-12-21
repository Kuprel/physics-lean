import math.RenyiPair

/-!
# What averaging before the logarithm does

Exchange two copies of each outcome. The single directed overlap
of the duplicated laws is the arithmetic mean. Averaging the two
logarithms instead yields the logarithm of the geometric mean.
These operations generally differ.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}
variable {W P Q : ι → ℝ} {α : ℝ}

def doubled (P Q : ι → ℝ) (x : ι × Fin 2) := if x.2 = 0 then P x.1/2 else Q x.1/2

theorem split_halves {p q : ℝ} (x : 0 < p) (y : 0 < q) (α : ℝ) :
    (p/2) ^ α * (q/2) ^ (1-α) = (p ^ α * q ^ (1-α))/2 := by
  rw [Real.div_rpow x.le (by norm_num),Real.div_rpow y.le (by norm_num),
    div_mul_div_comm,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    add_sub_cancel,Real.rpow_one]

theorem doubled_directed (h : Pair (fun _ => 1) P Q) (α : ℝ) :
    directed (fun _ => 1) (doubled P Q) (doubled Q P) α =
      (directed (fun _ => 1) P Q α + directed (fun _ => 1) Q P α)/2 := by
  rw [directed,directed,directed,Fintype.sum_prod_type,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.sum_univ_two,doubled,split_halves (h.left i) (h.right i),
    split_halves (h.right i) (h.left i),add_div]

theorem mean_discrepancy (p : 0 < u) (q : 0 < v) (h : u ≠ v) :
    (log u + log v)/2 < log ((u+v)/2) := by
  rw [← log_mul p.ne' q.ne',← log_sqrt (mul_pos p q).le,Real.log_lt_log_iff
    (sqrt_pos.mpr (mul_pos p q)) (by positivity),sqrt_lt (by positivity)]
  · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  positivity

theorem asymmetric_pair :
    ∃ P Q : Fin 2 → ℝ, Pair (fun _ => 1) P Q ∧
      directed (fun _ => 1) P Q 2 = 4/3 ∧ directed (fun _ => 1) Q P 2 = 5/4 ∧
      divergence (fun _ => 1) P Q 2 <
        log (directed (fun _ => 1) (doubled P Q) (doubled Q P) 2) := by
  let P : Fin 2 → ℝ := ![1/2,1/2]
  let Q : Fin 2 → ℝ := ![1/4,3/4]
  have k : Pair (fun _ => 1) P Q := by
    refine ⟨fun _ => zero_le_one,fun i => ?_,fun i => ?_,?_,?_⟩
    · fin_cases i <;> norm_num [P]
    · fin_cases i <;> norm_num [Q]
    · norm_num [P,Fin.sum_univ_two]
    norm_num [Q,Fin.sum_univ_two]
  have u : directed (fun _ => 1) P Q 2 = 4/3 := by
    norm_num [directed,P,Q,Fin.sum_univ_two,Real.rpow_two,Real.rpow_neg_one]
  have v : directed (fun _ => 1) Q P 2 = 5/4 := by
    norm_num [directed,P,Q,Fin.sum_univ_two,Real.rpow_two,Real.rpow_neg_one]
  refine ⟨P,Q,k,u,v,?_⟩
  rw [doubled_directed k,divergence,u,v,show (2:ℝ)-1=1 by norm_num,div_one,div_one]
  exact mean_discrepancy (by norm_num) (by norm_num) (by norm_num)

end
end Theory.RenyiRange
