import math.LoopRateLimit
import math.LoopTimeBound

/-!
# A bounded log ratio on dyadic times controls the full time test

The two time secants at any late integer have slopes between a
nearby dyadic slope and its limiting value. Their difference is
therefore of order 1/T.
-/
namespace Theory.LoopBounds.Dyadic
noncomputable section
set_option autoImplicit false

open Set Filter Topology

variable {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {C : ℝ}

theorem Bound.symmetric (b : Bound g C) (z : 0 ≤ C) (h : ConvexOn ℝ (Ioi 0) g)
    {x w : ℝ} (a : 4 ≤ x) (u : 0 < w) (e : 2*w ≤ x) :
    g (x-w)+g (x+w)-2*g x ≤ 4*C := by
  obtain ⟨n,p,q⟩ := exists_nat_pow_near (show 1 ≤ x/4 by linarith) (show (1:ℝ) < 2 by norm_num)
  change time n ≤ x/4 at p
  change x/4 < time (n+1) at q
  rw [twice] at q
  have f := after h (by linarith : 2*time n ≤ x-w) (by linarith : x-w < x)
  have m := before h (b.finite z) (by linarith : 0 < x) (by linarith : x < x+w)
  have j := (b.bracket z h n).2
  have k := mul_le_mul_of_nonneg_right j u.le
  have t : C/time n*w ≤ 4*C := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (time_pos n)]
    nlinarith only [mul_le_mul_of_nonneg_left (show w ≤ 4*time n by linarith) z]
  linarith only [f,m,k,t]

theorem Bound.time_test {R : ℕ} (b : Bound (G R) C) (z : 0 ≤ C)
    (h : ConvexOn ℝ (Ioi 0) (G R)) : BoundedTime G R := by
  refine ⟨4*C,?_⟩
  filter_upwards [eventually_ge_atTop 4,stretch_large.eventually (eventually_gt_atTop 0)]
    with T j k
  have m : (12:ℝ)*stretch T ≤ T := by exact_mod_cast stretch_le T
  have l := b.symmetric z h (show (4:ℝ) ≤ T by exact_mod_cast j)
    (show 0 < 6*(stretch T:ℝ) by positivity) (by linarith)
  simpa only [defect,shifted,neg_mul,← sub_eq_add_neg] using l

theorem bounded_of_eventually (a : ∃ C : ℝ, ∀ᶠ n in atTop, ratioLog g n ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ Bound g C := by
  obtain ⟨C,b⟩ := a
  obtain ⟨n,k⟩ := eventually_atTop.1 b
  obtain ⟨D,f⟩ := ((finite_Iic n).image (ratioLog g)).bddAbove
  refine ⟨max 0 (max C D),le_max_left _ _,fun m => ?_⟩
  apply le_max_of_le_right
  rcases le_total n m with p|p
  · exact le_max_of_le_left (k _ p)
  exact le_max_of_le_right (f (mem_image_of_mem _ p))

end
end Theory.LoopBounds.Dyadic
