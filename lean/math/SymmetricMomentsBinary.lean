import math.SymmetricMomentsEnvelope
import math.SymmetricMomentsSeparation

/-!
# Two support points attain every nondegenerate allowed pair

The centered logarithms can be chosen at opposite locations.
The two probabilities need not be equal.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b A B : ℝ}

def mix (p t s : ℝ) := p*exp (s*t) + (1-p)*exp (-(s*t))

theorem product (p t s : ℝ) :
    mix p t s * mix p t (-s) = 1 + 4*p*(1-p)*sinh (s*t)^2 := by
  have u : exp (s*t)*exp (-(s*t)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  simp only [mix,neg_mul,neg_neg,sinh_eq]
  linear_combination u

theorem mix_pos {p : ℝ} (u : 0 < p) (v : p < 1) (t s : ℝ) : 0 < mix p t s :=
  add_pos (mul_pos u (exp_pos _)) (mul_pos (sub_pos.mpr v) (exp_pos _))

theorem squared_ratio (h : 1 < A) : 0 < A^2-1 := by
  nlinarith only [h,sq_nonneg (A-1)]

theorem boundary_gt (p : 0 < a) (q : a < b) (h : 1 < A) :
    A < boundary a b A := by
  have u : 0 < arcosh A / a := div_pos (arcosh_pos h) p
  have k := cosh_lt_cosh.mpr (show |arcosh A| < |b * (arcosh A / a)| by
    rw [abs_of_pos (arcosh_pos h),abs_of_pos (mul_pos (p.trans q) u)]
    exact (mul_div_cancel₀ (arcosh A) p.ne').symm.trans_lt (mul_lt_mul_of_pos_right q u))
  rwa [cosh_arcosh h.le] at k

theorem binary (p : 0 < a) (q : a < b) (h : 1 < A) (k : boundary a b A ≤ B) :
    ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ w < 1 ∧
      mix w t a * mix w t (-a) = A^2 ∧ mix w t b * mix w t (-b) = B^2 := by
  let x := arcosh A / a
  have px : 0 < x := div_pos (arcosh_pos h) p
  have y := (sinh_pos_iff.mpr (mul_pos p px))
  have i : 1 < B := (h.trans (boundary_gt p q h)).trans_le k
  have j : sinh (b*x) ≤ √(B^2-1)/sinh (a*x) * sinh (a*x) := by
    rw [div_mul_cancel₀ _ y.ne']
    rw [le_sqrt (sinh_pos_iff.mpr (mul_pos (p.trans q) px)).le (squared_ratio i).le]
    rw [sinh_sq]
    exact sub_le_sub_right (pow_le_pow_left₀ (cosh_pos _).le k _) _
  obtain ⟨t,r,v⟩ := find_ratio p q px j
  have u := px.trans_le r
  have pt := sinh_pos_iff.mpr (mul_pos p u)
  obtain ⟨w,hw,hw',e⟩ := two_weights (div_pos y pt)
    ((div_le_one pt).mpr (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left r p.le)))
  refine ⟨t,w,u,hw,hw',?_,?_⟩
  · rw [product,e,← mul_pow,div_mul_cancel₀ _ pt.ne',sinh_sq,
      show a*x = arcosh A from mul_div_cancel₀ _ p.ne',cosh_arcosh h.le]
    ring
  rw [product,e,← mul_pow,v,
    show sinh (a*x) / sinh (a*t) * (√(B^2-1) / sinh (a*x) * sinh (a*t)) =
      √(B^2-1) by field_simp,sq_sqrt (squared_ratio i).le]
  ring

end
end Theory.SymmetricMoments
