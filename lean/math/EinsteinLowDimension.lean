import math.EinsteinWeyl

/-!
# Two and three dimensions

For a surface the full Einstein tensor vanishes for every metric.
In dimension three no Weyl curvature can survive. These results are
independent of signature and use no coordinate normal form.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction
variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem Alternating.two {K : Four 2 A} (h : Alternating K) :
    contract K = K 0 1 0 1 • (1 : Mat 2 A) := by
  have e : K 1 0 1 0 = K 0 1 0 1 := by rw [h.left,h.right 0 1,neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contract,Fin.sum_univ_two,h.left_self,h.right_self,e]

theorem Alternating.three_diagonal {K : Four 3 A} (h : Alternating K) (hc : contract K = 0)
    (a b : Fin 3) : K a b a b = 0 := by
  have rev (i j) : K i j i j = K j i j i := by rw [h.left,h.right j i,neg_neg]
  have t (j : Fin 3) : K 0 j 0 j + K 1 j 1 j + K 2 j 2 j = 0 := by
    simpa only [contract,of_apply,Fin.sum_univ_three,Matrix.zero_apply] using
      congrArg (fun M => M j j) hc
  have u := t 0
  have v := t 1
  have w := t 2
  simp only [h.left_self,zero_add,add_zero,rev 1 0,rev 2 0,rev 2 1] at u v w
  have e : K 0 1 0 1 = 0 := by
    apply Curvature.eq_zero_of_eq_neg
    rw [← add_eq_zero_iff_eq_neg]
    exact (show K 0 1 0 1 + K 0 1 0 1 =
        (K 0 1 0 1 + K 0 2 0 2) + (K 0 1 0 1 + K 1 2 1 2) -
          (K 0 2 0 2 + K 1 2 1 2) by abel).trans (by rw [u,v,w,zero_add,sub_zero])
  rw [e,zero_add] at u v
  fin_cases a <;> fin_cases b <;> simp [h.left_self,rev 1 0,rev 2 0,rev 2 1,u,v,e]

theorem Alternating.three {K : Four 3 A} (h : Alternating K) (hc : contract K = 0) :
    K = 0 := by
  have cross (a b d : Fin 3) : K a b a d = 0 := by
    by_cases hab : a = b
    · subst b; apply h.left_self
    by_cases had : a = d
    · subst d; apply h.right_self
    by_cases hbd : b = d
    · subst d; apply h.three_diagonal hc
    have c : ∑ i, K i b i d = 0 := congrArg (fun M => M b d) hc
    rw [Finset.sum_eq_single a] at c
    · exact c
    · intro i _ hi
      rcases (show i = b ∨ i = d by omega) with rfl|rfl
      · apply h.left_self
      · apply h.right_self
    · simp
  funext a b c d
  change K a b c d = 0
  by_cases hab : a = b
  · subst b; apply h.left_self
  by_cases hcd : c = d
  · subst d; apply h.right_self
  rcases (show a = c ∨ a = d ∨ b = c ∨ b = d by omega) with rfl|rfl|rfl|rfl
  · apply cross
  · rw [h.right,cross,neg_zero]
  · rw [h.left,cross,neg_zero]
  · rw [h.left,h.right b a,cross,neg_zero,neg_zero]

namespace Patch
variable (P : Patch 2 A)

def gaussian := P.Riem 0 1 0 1

theorem ricci_two : P.Ric = P.gaussian • P.g := by
  rw [P.ricci_recovery,P.pair_skew.two,Matrix.mul_smul,Matrix.mul_one]
  rfl

theorem scalar_two : P.R = (2 : ℝ) • P.gaussian := by
  rw [← P.tr_ric,P.ricci_two,P.tr_metric]
  norm_num

theorem einstein_two : P.G = 0 := by
  rw [einstein_correction,correct,tr_ric,scalar_two,smul_smul,one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul,P.ricci_two,sub_self]

theorem equation_two (Λ κ : ℝ) (T : Mat 2 A) :
    P.Equation Λ κ T ↔ Λ • P.g = κ • T := by rw [Equation,P.einstein_two,zero_add]

theorem weyl_three (Q : Patch 3 A) : Q.Weyl = 0 :=
  Q.weyl_alternating.three (Q.weyl_traceless le_rfl)

theorem riemann_three (Q : Patch 3 A) : Q.Riem = outer Q.Schouten := by
  rw [Q.weyl_decomposition,Q.weyl_three,add_zero]

theorem flat_three (Q : Patch 3 A) : Q.Riem = 0 ↔ Q.Ric = 0 := by
  simp only [Q.weyl_and_ricci,Q.weyl_three,true_and]

end Patch
end
end Theory.EinsteinGeometry
