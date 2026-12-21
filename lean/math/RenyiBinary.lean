import math.RenyiWindow

/-!
# Every permitted pair is attained on two outcomes

After fixing the weights and the distance between log likelihoods,
one translation normalizes both probabilities simultaneously.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

def weights (f w : ℝ) : Fin 2 → ℝ := ![f*w,f*(1-w)]

def scores (t z : ℝ) : Fin 2 → ℝ := ![z+t,z-t]

theorem shifted (f w t z s : ℝ) :
    value (weights f w) (scores t z) s = f * exp (s*z) * mix w t s := by
  simp [value,weights,scores,Fin.sum_univ_two,mix,mul_add,sub_eq_add_neg,exp_add]
  ring

theorem attain_product (p : 0 < a) (q : a < b) (h : allowed a b A B) :
    ∃ w t : ℝ, 0 < w ∧ w < 1 ∧
      √(mix w t (-a)*mix w t a) = A ∧ √(mix w t (-b)*mix w t b) = B := by
  obtain ⟨w,t,u,v,⟨_,_,_,_,d,e⟩,⟨_,_,_,_,g,k⟩⟩ := two_point p q h
  have r (s L R) (i : Sample (distribution w t) (fun _ => 1) id s L R) :
      √(mix w t (-s)*mix w t s) = √(L*R) := by
    rw [← (sample u.le v.le t s).low,← (sample u.le v.le t s).high,i.low,i.high]
  exact ⟨w,t,u,v,(r _ _ _ d).trans e.symm,(r _ _ _ g).trans k.symm⟩

theorem normalize (u : 0 < f) (p : 0 < w) (q : w < 1)
    (d : √(mix w t (-1)*mix w t 1) = 1/f) :
    ∃ D : Profile (Fin 2), (∀ i, 0 < D.weight i) ∧ D.affinity = f ∧
      ∀ s, D.geom s = f * √(mix w t (-s)*mix w t s) := by
  let z := log (f * mix w t (-1))
  have e := mul_pos u (mix_pos p q t (-1))
  have h : exp z = f * mix w t (-1) := exp_log e
  have i := congrArg (fun x : ℝ => x^2) d
  change (√(mix w t (-1)*mix w t 1))^2 = (1/f)^2 at i
  rw [sq_sqrt (mul_pos (mix_pos p q t _) (mix_pos p q t _)).le] at i
  have k : ∀ j, 0 < weights f w j := by
    intro j
    fin_cases j
    · exact mul_pos u p
    exact mul_pos u (sub_pos.mpr q)
  have high : value (weights f w) (scores t z) 1 = 1 := by
    rw [shifted,one_mul,h,show f * (f * mix w t (-1)) * mix w t 1 =
      f^2 * (mix w t (-1)*mix w t 1) by ring,i]
    field_simp
  have low : value (weights f w) (scores t z) (-1) = 1 := by
    rw [shifted,neg_one_mul,exp_neg,h]
    have r := mix_pos p q t (-1)
    field_simp
  refine ⟨⟨weights f w,scores t z,fun j => (k j).le,high,low⟩,k,?_,fun s => ?_⟩
  · change ∑ j, weights f w j = f
    simp [weights,Fin.sum_univ_two]
    ring
  change √(value (weights f w) (scores t z) (-s) * value (weights f w) (scores t z) s) = _
  rw [shifted,shifted,neg_mul,exp_neg,show f * (exp (s*z))⁻¹ * mix w t (-s) *
    (f * exp (s*z) * mix w t s) = f^2 * (mix w t (-s)*mix w t s) by field_simp,
    sqrt_mul (sq_nonneg _),sqrt_sq u.le]

theorem profile_iff (p : 0 < s) (q : s ≠ 1) (u : 0 < f) :
    (∃ D : Profile (Fin 2), (∀ i, 0 < D.weight i) ∧ D.affinity = f ∧ D.geom s = v) ↔
      window s f v := by
  constructor
  · rintro ⟨D,_,rfl,rfl⟩
    exact D.necessary p q
  intro h
  suffices ∃ w t, 0 < w ∧ w < 1 ∧ √(mix w t (-1)*mix w t 1) = 1/f ∧
      √(mix w t (-s)*mix w t s) = v/f by
    obtain ⟨_,_,k,l,i,j⟩ := this
    obtain ⟨D,e,d,g⟩ := normalize u k l i
    exact ⟨D,e,d,(g s).trans (by rw [j,mul_div_cancel₀ _ u.ne'])⟩
  rcases lt_or_gt_of_ne q with r|r
  · obtain ⟨w,t,k,l,i,j⟩ := attain_product p r ((inner_iff p r u).mpr h)
    exact ⟨w,t,k,l,j,i⟩
  exact attain_product one_pos r ((outer_iff r u).mpr h)

end
end Theory.RenyiRange
