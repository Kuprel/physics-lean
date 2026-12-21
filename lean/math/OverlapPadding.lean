import math.OverlapLines
import math.OverlapDecay

/-!
# Two strictly positive laws with two extra levels

A small filler weight on each extra level keeps both laws faithful.
It decays quickly enough at every observed order.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

def padding := (R.A 0+R.D 0)/min (R.a 0) (1-R.a n)

theorem pad_pos (h : 0 < n) : 0 < R.padding :=
  div_pos (add_pos (R.pos h.le) (lt_of_lt_of_le (by norm_num) (R.slope h)))
    (lt_min R.first (sub_pos.mpr R.last))

theorem pad_bound (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1)) :
    R.line i s ≤ R.padding * s ∧ R.line i s ≤ R.padding * (1-s) := by
  have z : 0 < n := Nat.zero_lt_of_lt h
  have lt := (R.increasing h le_rfl).trans_lt R.last
  have u : R.line i s ≤ R.A 0+R.D 0 := by
    apply (R.minimum h z l r).trans
    exact add_le_add le_rfl (mul_le_of_le_one_right (by linarith only [R.slope z]) (r.trans lt.le))
  have e : R.padding * min (R.a 0) (1-R.a n) = R.A 0+R.D 0 :=
    div_mul_cancel₀ _ (lt_min R.first (sub_pos.mpr R.last)).ne'
  rw [← e] at u
  exact ⟨u.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
    ((R.increasing (Nat.zero_le _) h.le).trans l)) (R.pad_pos z).le),
    u.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (sub_le_sub_left (r.trans (R.increasing h le_rfl)) 1)) (R.pad_pos z).le)⟩

def smallP (T : ℝ) (i : Fin n) := decay (R.A i) T
def smallQ (T : ℝ) (i : Fin n) := decay (R.A i+R.D i) T

def residual (f : Fin n → ℝ) (T : ℝ) := 1-((∑ i, f i)+decay R.padding T)

def P (T : ℝ) : Fin n ⊕ Fin 2 → ℝ :=
  Sum.elim (R.smallP T) ![R.residual (R.smallP T) T,decay R.padding T]

def Q (T : ℝ) : Fin n ⊕ Fin 2 → ℝ :=
  Sum.elim (R.smallQ T) ![decay R.padding T,R.residual (R.smallQ T) T]

theorem totals (T : ℝ) :
    (∑ i, R.P T i) = 1 ∧ (∑ i, R.Q T i) = 1 := by
  simp only [P,Q,Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,residual]
  constructor <;> ring

theorem small_limits :
    Tendsto (fun T => ∑ i, R.smallP T i) atTop (𝓝 0) ∧
      Tendsto (fun T => ∑ i, R.smallQ T i) atTop (𝓝 0) := by
  have e : (∑ _ : Fin n, (0:ℝ)) = 0 := by simp
  constructor
  · rw [← e]
    exact tendsto_finsetSum _ fun i _ => vanish (R.pos i.isLt.le)
  rw [← e]
  exact tendsto_finsetSum _ fun i _ =>
    vanish (add_pos (R.pos i.isLt.le) (lt_of_lt_of_le (by norm_num) (R.slope i.isLt)))

theorem positive (h : 0 < n) :
    ∀ᶠ T in atTop, (∀ i, 0 < R.P T i) ∧ (∀ i, 0 < R.Q T i) := by
  have i := R.small_limits.1.add (vanish (R.pad_pos h))
  have j := R.small_limits.2.add (vanish (R.pad_pos h))
  rw [zero_add] at i j
  filter_upwards [i.eventually (gt_mem_nhds zero_lt_one),
    j.eventually (gt_mem_nhds zero_lt_one)] with T p q
  constructor
  · rintro (k|k)
    · exact exp_pos _
    fin_cases k
    · exact sub_pos.mpr p
    exact exp_pos _
  rintro (k|k)
  · exact exp_pos _
  fin_cases k
  · exact exp_pos _
  exact sub_pos.mpr q

end Orders

end
end Theory.OverlapDimension.Bands
