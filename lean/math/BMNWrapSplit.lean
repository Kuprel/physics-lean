import math.BMNWrapFraction

/-!
# Partial fractions over the real line, including charge one
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter

theorem box_ae (r : ℝ) : ∀ᵐ x, 0 < box r x := by
  have single (c : ℝ) : ∀ᵐ x, x ≠ c := by simp [ae_iff]
  filter_upwards [single center,single (-center)] with x a b
  have s : x+center ≠ 0 := by rwa [ne_eq,← eq_neg_iff_add_eq_zero]
  have t : x+-center ≠ 0 := by rwa [← sub_eq_add_neg,sub_ne_zero]
  rw [box_eq]
  unfold shifted
  positivity

theorem split_fields {y m n v c d : ℝ} (hy : y ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hv : v ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (b u p w : ℝ)
    (e : b*c*(d*m)^4 = u*c*(n*v) + y^4*(w*m^4*n + p*d^4*v)) :
    b/(y^4*n*v) = u/((d*m)^4*y^4) + w/(c*d^4*v) + p/(c*m^4*n) := by
  field_simp
  linear_combination e

theorem middle_eq {q x : ℝ} (hq : 0 < q) :
    middle q x = mainNum q (x^2+q^2)/(joint q^4*(x^2+q^2)^4) := by
  have := joint_pos q
  unfold middle mainNum pole
  field_simp

theorem split_identity {q x : ℝ} (hq : 0 < q) (hm : 0 < box (q-1) x)
    (hp : 0 < box (q+1) x) :
    mirror q x = middle q x + side q x + side (-q) x := by
  have e := certificate q (x^2+q^2)
  rw [← product_box,← box_left,← box_right,crossNum,crossNum,neg_neg,← box_left,← box_right,
    joint_eq] at e
  rw [mirror,middle_eq hq,side,side,neg_sq,show depth (-q) = depth q by simp [depth],
    show -q+1 = -(q-1) by ring,box_neg,joint_eq]
  exact split_fields (by positivity) (link_pos (-q)).ne' hm.ne' hp.ne' (depth_pos q).ne'
    (link_pos q).ne' _ _ _ _ e

theorem partial_fractions {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x, mirror q x = middle q x + side q x + side (-q) x := by
  filter_upwards [box_ae (q-1),box_ae (q+1)] with x a b
  exact split_identity hq a b

end
end Theory.PlaneWave.Wrapping
