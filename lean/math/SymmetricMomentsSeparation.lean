import math.SymmetricMomentsTangent

/-!
# The separation of two intensities

At fixed positive spacings a < b the ratio sinh(b t) / sinh(a t)
takes every value above its starting value on a positive ray.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t s R : ℝ}

theorem large_ratio (p : 0 < a) (q : a < b) (r : 0 < t) (R : ℝ) :
    ∃ s ≥ t, R * sinh (a*s) ≤ sinh (b*s) := by
  let u := max 1 R
  have hu : 1 ≤ u := le_max_left _ _
  let s := max t (arcosh u / (b-a))
  have j : t ≤ s := le_max_left _ _
  have w : arcosh u ≤ (b-a)*s := by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr q)).mp (le_max_right _ _)
  have y : 0 < a*s := mul_pos p (r.trans_le j)
  have z : 0 < (b-a)*s := mul_pos (sub_pos.mpr q) (r.trans_le j)
  have k : R ≤ cosh ((b-a)*s) := by
    have f := cosh_le_cosh.mpr (show |arcosh u| ≤ |(b-a)*s| from by
      rw [abs_of_nonneg (arcosh_nonneg hu),abs_of_pos z]; exact w)
    rw [cosh_arcosh hu] at f
    exact (le_max_right _ _).trans f
  refine ⟨s,j,?_⟩
  rw [show b*s = (b-a)*s+a*s by ring,sinh_add]
  exact le_add_of_nonneg_of_le (mul_nonneg (sinh_pos_iff.mpr z).le (cosh_pos _).le)
    (mul_le_mul_of_nonneg_right k (sinh_pos_iff.mpr y).le)

theorem find_ratio (p : 0 < a) (q : a < b) (r : 0 < t)
    (u : sinh (b*t) ≤ R * sinh (a*t)) :
    ∃ s ≥ t, sinh (b*s) = R * sinh (a*s) := by
  obtain ⟨z,h,v⟩ := large_ratio p q r R
  have c : Continuous fun y => sinh (b*y) - R*sinh (a*y) := by fun_prop
  obtain ⟨w,d,e⟩ := intermediate_value_Icc h c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr u,sub_nonneg.mpr v⟩)
  exact ⟨w,d.1,sub_eq_zero.mp e⟩

theorem two_weights {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ 4*w*(1-w) = d^2 := by
  have k : 0 ≤ 1-d^2 := sub_nonneg.mpr (pow_le_one₀ p.le q)
  have v : √(1-d^2) < 1 := by
    rw [sqrt_lt (by positivity) (by positivity)]
    linarith only [sq_pos_of_pos p]
  exact ⟨(1+√(1-d^2))/2,by positivity,by linarith,by linarith only [sq_sqrt k]⟩

end
end Theory.SymmetricMoments
