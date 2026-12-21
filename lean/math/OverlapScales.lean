import math.OverlapPadding
import math.OverlapBandCells

/-!
# Lower and upper bounds on each observed power sum
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

def value (T s : ℝ) := ∑ i, sample s (R.P T i) (R.Q T i)

theorem exact_line (i : Fin n) (T s : ℝ) :
    sample s (R.P T (.inl i)) (R.Q T (.inl i)) = decay (R.line i s) T := by
  change decay (R.A i) T ^ (1-s) * decay (R.A i+R.D i) T ^ s = _
  rw [power_exp,power_exp,decay,decay,decay,← exp_add,line]
  congr 1
  ring

theorem bound (p : 0 < T) (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1))
    (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j) (j : Fin n ⊕ Fin 2) :
    sample s (R.P T j) (R.Q T j) ≤ decay (R.line i s) T := by
  have u := (R.inside h.le).1.trans_le l
  have v := r.trans_lt (R.inside h).2
  have b := R.pad_bound h l r
  have o := Real.rpow_le_one (x j).le
    ((single_le_sum (f:=R.P T) (fun k _ => (x k).le) (mem_univ j)).trans_eq (R.totals T).1)
    (sub_nonneg.mpr v.le)
  have m := Real.rpow_le_one (y j).le
    ((single_le_sum (f:=R.Q T) (fun k _ => (y k).le) (mem_univ j)).trans_eq (R.totals T).2) u.le
  rcases j with j|j
  · rw [R.exact_line]
    exact increasing_scale p (R.minimum h j.isLt l r)
  fin_cases j
  · unfold sample
    apply (mul_le_of_le_one_left (Real.rpow_nonneg (y _).le _) o).trans
    change decay R.padding T ^ s ≤ _
    rw [power_exp]
    exact increasing_scale p b.1
  unfold sample
  apply (mul_le_of_le_one_right (Real.rpow_nonneg (x _).le _) m).trans
  change decay R.padding T ^ (1-s) ≤ _
  rw [power_exp]
  exact increasing_scale p b.2

theorem scale (p : 0 < T) (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1))
    (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j) :
    decay (R.line i s) T ≤ R.value T s ∧
      R.value T s ≤ (n+2:ℝ)*decay (R.line i s) T := by
  unfold value
  constructor
  · rw [← R.exact_line ⟨i,h⟩]
    exact single_le_sum (f:=fun j => sample s (R.P T j) (R.Q T j))
      (fun k _ => sample_nn _ (x k).le (y k).le) (mem_univ _)
  have k := sum_le_sum (s:=univ) (fun j _ => R.bound p h l r x y j)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_add,Nat.cast_ofNat] using k

end Orders

end
end Theory.OverlapDimension.Bands
