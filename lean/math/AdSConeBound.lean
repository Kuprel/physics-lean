import math.AdSCone

/-!
# A radius and time bound on concentration

If A drops below one half on a sphere of radius x, the initial
mass inside its comparison cone must exceed x²/2. The small-data
estimate and reflection at the boundary give one uniform bound
on the reachable mass, even when the cone meets the boundary.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t ε x : ℝ} {k : ℕ}
  (h : s.solves T) (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
include h u p

theorem reachable (a : smallScalar s k ε) (b : 2 ≤ k) (q : 0 ≤ ε) :
    mass s t x ≤ 8*ε^2*(x+boundaryTime s t)^4 := by
  have v := u.1.trans u.2
  have l := add_pos_of_pos_of_nonneg p.1 (u.1.trans (clock_ge h u))
  by_cases j : x + boundaryTime s t < π/2
  · have r : mass s t x ≤ mass s 0 (x+boundaryTime s t) := by
      simpa only [time_zero,sub_zero] using cone_in h le_rfl u.1 u.2 p (by simpa using j)
    exact (r.trans (ball_initial h v a b q ⟨l,j⟩)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sn ⟨l,j⟩).le (sin_le l.le) 4) (by positivity))
  have m : 1 ≤ x + boundaryTime s t := by linarith [Real.pi_gt_three]
  exact ((mass_le h u (Ioo_subset_Ico_self p)).trans (total_initial h v a b q)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ m))

theorem first_reach (a : smallScalar s k ε) (b : 2 ≤ k) (q : 0 ≤ ε) (n : s.A (t,x) < 1/2) :
    x < 4*ε*(x+boundaryTime s t)^2 := by
  have j : x^2*(1/2) < mass s t x :=
    (mul_le_mul_of_nonneg_right (factor_ge p) (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt
      (mul_lt_mul_of_pos_left (by linarith only [n]) (coeff p).1)
  have m := j.trans_le (reachable h u p a b q)
  apply (sq_lt_sq₀ p.1.le (by positivity)).mp
  linarith only [m]

theorem short_time (a : s.small k ε) (b : 2 ≤ k) (q : 0 < ε) (w : ε ≤ 1/8)
    (n : s.A (t,x) < 1/2) :
    x < boundaryTime s t ∧ x < 16*ε*boundaryTime s t^2 := by
  have v := first_reach h u p (scalar_small a) b q.le n
  have z := u.1.trans (clock_ge h u)
  have l := p.1
  have r : x < boundaryTime s t := by
    by_contra! j
    have c := near_center h u p a b q n
    have m : 16*ε*x ≤ 1 := by
      linarith only [mul_le_mul w (show x ≤ 1/2 by linarith) l.le (by norm_num)]
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show x+boundaryTime s t ≤ 2*x by linarith) 2)
      (by positivity : 0 ≤ 4*ε)
    linarith only [v,h₁,mul_le_mul_of_nonneg_right m l.le]
  refine ⟨r,v.trans_le ?_⟩
  have j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show x+boundaryTime s t ≤ 2*boundaryTime s t by linarith) 2)
    (by positivity : 0 ≤ 4*ε)
  linarith only [j]

end
end Theory.AdSConcentration
