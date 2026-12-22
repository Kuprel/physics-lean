import math.AdSIncoming
import math.AdSObserver

/-!
# Light speeds along the inward crossing

Mass monotonicity bounds A from above along the light ray.
The ratio of the local coordinate speed to the clock rate at
radius 4x is bounded by 4A/3 on the entire crossing.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

def allowance (s : Evolution) (T x : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  s.A (T,x) + 4*(r t-x)/x

variable {s : Evolution} {a T t x : ℝ} {r : ℝ → ℝ}
  (h : s.solves T) (l : 0 < x) (b : 4*x ≤ 1) (c : Crossing s a T x r) (z : t ∈ Icc a T)

theorem Crossing.valid (c : Crossing s a T x r) (z : t ∈ Icc a T) :
    t ∈ Icc (0:ℝ) T := ⟨c.start_time.1.le.trans z.1,z.2⟩

include h l b c z

theorem path_null :
    radialMetric s t (r t) 1 (deriv r t) = 0 := by
  rw [(c.inward t z).deriv]
  exact radial_null h (c.valid z) (inner_space l (by linarith only [b,l]) (c.annulus t z))

theorem infall_A : s.A (t,r t) ≤ allowance s T x r t := by
  have v := c.annulus t z
  have w : 2*x ≤ 1 := by linarith only [b,l]
  have p := small_radius l (by linarith only [b] : x ≤ 1)
  have q := inner_space l w v
  have y := pos h (right_mem_Icc.mpr ((c.valid z).1.trans z.2)) (Ioo_subset_Icc_self p)
  have e := delay_geometry p q v.1 (by norm_num)
    (cap_four q.1 (by linarith only [v.2,b])) y.le
  have j := path_mass h l w c z
  rw [mass,mass] at j
  unfold allowance
  apply le_of_mul_le_mul_right _ (coeff q).1
  linarith only [j,e]

theorem allowance_pos : 0 < allowance s T x r t :=
  (pos h (c.valid z) (Ioo_subset_Icc_self (inner_space l (by linarith only [b,l])
    (c.annulus t z)))).trans_le (infall_A h l b c z)

theorem infall_speed :
    3*s.speed (t,r t) ≤ 4 * allowance s T x r t * lapseAt s (4*x) t := by
  have u := c.valid z
  have v := c.annulus t z
  have p := inner_space l (by linarith only [b,l]) v
  have q := small_radius (show 0 < 2*r t by linarith only [p.1])
    (by linarith only [v.2,b])
  have y := small_radius (by positivity) b
  have w := (speed_order h u (Ioo_subset_Icc_self q) (Ioo_subset_Icc_self y)
    (by linarith only [v.2])).trans (speed_le_observer h u y)
  have f := (double_speed h u p q).trans (mul_le_mul (infall_A h l b c z)
    w (speed_pos h u (Ioo_subset_Icc_self q)).le (allowance_pos h l b c z).le)
  linarith only [f]

omit h l b in
theorem allowance_rate :
    HasDerivAt (allowance s T x r) (4*(-s.speed (t,r t))/x) t :=
  ((((c.inward t z).sub_const x).const_mul (4:ℝ)).div_const x).const_add _

end
end Theory.AdSConcentration
