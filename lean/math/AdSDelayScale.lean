import math.AdSContrastTest
import math.AdSCone

/-!
# Relative radial growth and the boundary clock

At radius y ≤ 1/2 the logarithmic derivative of sin²(y)/cos⁴(y)
is at most 4/y. The constant can be taken arbitrarily close to 2
by shrinking the radial interval. The boundary clock controls the
speed with the extra factor A, even if the lapse grows very large.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t x y K : ℝ}

theorem delay_speed (h : s.solves T) (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    s.speed (t,x) ≤ s.A (t,x) * s.speed (t,π/2) := by
  have d : AntitoneOn (fun z => s.δ (t,z)) (Icc (0:ℝ) (π/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := radial s.δ t) (convex_Icc _ _)
      (fun _ _ => (space_deriv (smooth_δ s) t _).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun _ _ => (space_deriv (smooth_δ s) t _).hasDerivWithinAt
    rw [interior_Icc]
    intro z hz
    rw [(constraints h u hz).2,neg_mul,neg_mul]
    have v := sn hz
    have w := co hz
    unfold energy
    exact neg_nonpos.mpr (by positivity)
  have r := d (Ioo_subset_Icc_self p) (right_mem_Icc.mpr (by positivity)) p.2.le
  rw [Evolution.speed,Evolution.speed,(h t u).2.2.1,one_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg r))
    (pos h u (Ioo_subset_Icc_self p)).le

theorem drift_cap (p : x ∈ interiorRadius) (a : 0 < K)
    (b : (K+2)*x^2 ≤ K-2) : x * drift x ≤ K := by
  have c := co p
  have v := sn p
  have l := p.1
  have w := le_tan l.le p.2
  rw [tan_eq_sin_div_cos,le_div_iff₀ c] at w
  have z := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ v.le (sin_le l.le) 2) (by positivity : 0 ≤ K+2)
  have r : 2+2*sin x^2 ≤ K*cos x^2 := by
    linarith only [z,b,congrArg (fun w => K*w) (sin_sq_add_cos_sq x)]
  rw [drift,← mul_div_assoc,div_le_iff₀ (mul_pos v c)]
  linarith only [mul_le_mul_of_nonneg_left r l.le,
    mul_le_mul_of_nonneg_left w (mul_pos a c).le]

theorem factor_order : MonotoneOn factor interiorRadius := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => drift z * factor z)
    (convex_Ioo _ _) (fun _ v => (factor_deriv v).continuousAt.continuousWithinAt) ?_ ?_
  · rw [isOpen_Ioo.interior_eq]
    exact fun _ v => (factor_deriv v).hasDerivWithinAt
  rw [isOpen_Ioo.interior_eq]
  exact fun _ v => (mul_pos (coeff v).2.1 (coeff v).1).le

theorem relative_growth (p : x ∈ interiorRadius) (q : y ∈ interiorRadius) (l : x ≤ y)
    (a : 0 < K) (b : (K+2)*y^2 ≤ K-2) :
    x * (factor y - factor x) ≤ K * (y-x) * factor y := by
  rcases l.eq_or_lt with e|k
  · simp [e]
  obtain ⟨z,r,m⟩ := exists_hasDerivAt_eq_slope factor (fun w => drift w * factor w) k
    (fun _ v => (factor_deriv (between p q v)).continuousAt.continuousWithinAt)
    (fun _ v => factor_deriv (between p q (Ioo_subset_Icc_self v)))
  have g := between p q (Ioo_subset_Icc_self r)
  have f := drift_cap g a ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ g.1.le r.2.le 2) (by positivity : 0 ≤ K+2)).trans b)
  have v := mul_le_mul
    ((mul_le_mul_of_nonneg_right r.1.le (coeff g).2.1.le).trans f)
    (factor_order g q r.2.le) (coeff g).1.le a.le
  rw [← (eq_div_iff (sub_pos.mpr k).ne').mp m]
  linarith only [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr l)]

theorem delay_geometry (p : x ∈ interiorRadius) (q : y ∈ interiorRadius) (l : x ≤ y)
    (a : 0 < K) (b : (K+2)*y^2 ≤ K-2) {c : ℝ} (r : 0 ≤ c) :
    factor y - factor x * (1-c) ≤ (c + K*(y-x)/x)*factor y := by
  have j := relative_growth p q l a b
  apply le_of_mul_le_mul_left _ p.1
  have w := mul_le_mul_of_nonneg_left (factor_order p q l) (mul_nonneg p.1.le r)
  rw [add_mul,mul_add,← mul_assoc x (K*(y-x)/x),mul_div_cancel₀ _ p.1.ne']
  linarith only [j,w]

end
end Theory.AdSConcentration
