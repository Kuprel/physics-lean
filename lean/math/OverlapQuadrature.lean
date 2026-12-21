import math.OverlapGram

/-!
# Constructing a two-point law from the first three moments

Only the fourth moment may fall short of one. The remaining mass
will populate an outcome seen only by the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

def nodes (w d e : ℝ) (n : ℕ) := w*d^n+(1-w)*e^n

def TwoNodes (f u v w d e : ℝ) :=
  0 ≤ d ∧ d ≤ e ∧ 0 ≤ w ∧ w ≤ 1 ∧ nodes w d e 1 = u ∧ nodes w d e 2 = f ∧
  nodes w d e 3 = v ∧ nodes w d e 4 ≤ 1

theorem node_recurrence (w : ℝ) (h : d+e = a) (k : d*e = b) (n : ℕ) :
    nodes w d e (n+2) = a*nodes w d e (n+1)-b*nodes w d e n := by
  rw [← h,← k]
  simp only [nodes,pow_add,pow_one]
  ring

theorem find_nodes (p : 0 ≤ u) (q : 0 ≤ b) (k : u^2-a*u+b < 0) :
    ∃ d e, 0 ≤ d ∧ d < u ∧ u < e ∧ d+e = a ∧ d*e = b := by
  let F := fun x : ℝ => x^2-a*x+b
  have c : Continuous F := by unfold F; fun_prop
  have g : 0 ≤ F 0 := by simpa [F] using q
  obtain ⟨d,⟨h,l⟩,t⟩ := intermediate_value_Icc' p c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F u) (F 0) from ⟨k.le,g⟩)
  have x : d < u := l.lt_of_ne fun r => k.ne (by rw [← r]; exact t)
  have y : (u-d)*(u-(a-d)) < 0 := by unfold F at t; linarith only [k,t]
  refine ⟨d,a-d,h,x,?_,by ring,?_⟩
  · exact sub_neg.mp (neg_of_mul_neg_right y (sub_pos.mpr x).le)
  unfold F at t
  linarith only [t]

theorem assemble (h : Allowed f u v) (k : u^2 < f) :
    ∃ w d e, TwoNodes f u v w d e := by
  let a := (v-u*f)/(f-u^2)
  let b := (u*v-f^2)/(f-u^2)
  have t := sub_pos.mpr k
  have bp : 0 ≤ b := div_nonneg (sub_nonneg.mpr h.middle) t.le
  have i : a*u-b = f := by unfold a b; field_simp; ring
  have j : a*f-b*u = v := by unfold a b; field_simp; ring
  have m : a*v-b*f ≤ 1 := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_le_iff₀ t]
    linarith only [h.gram]
  obtain ⟨d,e,p,q,r,l,o⟩ := find_nodes h.u_nn bp (show u^2-a*u+b < 0 by linarith only [i,k])
  let w := (e-u)/(e-d)
  have z := sub_pos.mpr (q.trans r)
  have f0 : nodes w d e 0 = 1 := by simp [nodes]
  have f1 : nodes w d e 1 = u := by unfold w nodes; field_simp; ring
  have f2 : nodes w d e 2 = f := by
    rw [node_recurrence w l o 0,f0,f1,mul_one,i]
  have f3 : nodes w d e 3 = v := by
    rw [node_recurrence w l o 1,f1,f2,j]
  refine ⟨w,d,e,p,(q.trans r).le,(div_pos (sub_pos.mpr r) z).le,
    (div_le_one z).mpr (by linarith only [q]),f1,f2,f3,?_⟩
  rw [node_recurrence w l o 2,f2,f3]
  exact m

theorem build_nodes (h : Allowed f u v) :
    ∃ w d e, TwoNodes f u v w d e := by
  rcases h.square.eq_or_lt with k|k
  · have x : v = u*f := by
      have e := h.gram
      rw [k,sub_self,zero_mul] at e
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))
    have l : u^4 ≤ 1 := by
      rw [show u^4 = (u^2)^2 by ring,k]
      exact pow_le_one₀ h.f_nn h.f_le
    refine ⟨1,u,u,h.u_nn,le_rfl,zero_le_one,le_rfl,?_,?_,?_,?_⟩
    · simp [nodes]
    · simpa [nodes] using k
    · simp [nodes,x,← k,pow_succ]
      ring
    simpa [nodes] using l
  exact assemble h k

end
end Theory.OverlapDimension
