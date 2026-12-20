import math.WilsonBendRate

/-!
# A spatial doubling estimate at one separation

Apply the second and fourth spatial moment inequalities to the
original field. Its spatial differences cancel the constant part.
An upper bound for the curvature in terms of the first derivative
allows the quadratic scale of those differences to cancel too.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology

variable (A : Data) {t s q : ℝ}

theorem second_limit_zero : Tendsto A.second atTop (𝓝 0) := by
  have h := A.lap_zero.add (((tendsto_const_nhds (x:=(7:ℝ))).div_atTop
    (tendsto_id (x:=(atTop : Filter ℝ)))).mul_const (A.X 1))
  rw [zero_mul,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r p using A.curvature_nonneg p
  filter_upwards [eventually_ge_atTop 1] with r p
  have a := zero_lt_one.trans_le p
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (A.x_falls (show (0:ℝ) < 1 by norm_num) a p)
    (by positivity))

variable (pos : ∀ r, 0 < r → 0 < A.second r)
  (anti : AntitoneOn A.curvatureRate (Ioi 0))

include pos anti in
theorem curvature_cap (p : 0 < t) : A.second t ≤ A.curvatureRate t * A.X t := by
  let h := A.curvatureRate t
  have v := A.curvatureRate_pos (pos t p) p
  have w : MonotoneOn (fun r => A.second r - h*A.X r) (Ici t) := by
    apply rising_from (d:=fun r => -A.third r - h*(-A.second r))
      (fun r b => (A.d_second (p.trans_le b)).sub ((A.dx r (p.trans_le b)).const_mul h))
    intro r b
    have u := p.trans_le b
    have k : A.third r / A.second r ≤ h := anti p u b
    linarith only [(div_le_iff₀ (pos r u)).mp k]
  apply sub_nonpos.mp
  apply ge_of_tendsto A.second_limit_zero
  filter_upwards [eventually_ge_atTop t] with r b
  exact (w (mem_Ici.mpr le_rfl) b b).trans
    (sub_le_self _ (mul_nonneg v.le (A.down _ (p.trans_le b))))

include pos anti in
theorem spatial_second_strict (p : 0 < t) : 0 < A.spatialSecond t := by
  have a := pos t p
  have b := pos_of_mul_pos_right (a.trans_le (A.curvature_cap pos anti p))
    (A.curvatureRate_pos a p).le
  exact mul_pos (by positivity) b

include pos anti in
theorem fourth_relative (p : 0 < t) :
    t * A.spatialFourth t ≤ 9 * (A.curvatureRate t + 1/t) * A.spatialSecond t := by
  have b := A.curvature_cap pos anti p
  rw [spatialFourth,spatialSecond]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b p.le]

/- If doubling loses a factor q below 4, the rate at this time
must be large. No division by a spatial difference is needed. -/
include pos anti in
theorem scale_bound (p : 0 < t) (a : 0 < s)
    (b : (2*s)^2*A.spatialSecond t - (2*s)^4*A.spatialFourth t/12 ≤
      q * (s^2*A.spatialSecond t)) :
    4-q ≤ 12*(s^2/t)*(A.curvatureRate t + 1/t) := by
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos a)
    (A.spatial_second_strict pos anti p))
  have k := mul_le_mul_of_nonneg_left (A.fourth_relative pos anti p)
    (show 0 ≤ s^4/t by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ p.ne'] at k
  rw [show 12*(s^2/t)*(A.curvatureRate t+1/t)*(s^2*A.spatialSecond t) =
    4/3*(s^4/t*(9*(A.curvatureRate t+1/t)*A.spatialSecond t)) by ring]
  linarith only [b,k]

end
end Theory.WilsonInvariant.Data

namespace Theory.WilsonLaplace.Quartic
noncomputable section
open Set Filter Topology WilsonAxes WilsonJet WilsonInvariant

variable {t i : Index} {F : V → ℝ} {P : Index → V → ℝ} {b r s q : ℝ}

/-- The loss from the original pair on one axis. -/
def sideChange (t i : Index) (F : V → ℝ) (r s : ℝ) :=
  F (spine t r) - F (point t i r s)

theorem raw_transverse (w : Covariant t F) (e : i ∈ side t)
    (p : 0 < r) (s : ℝ) :
    transverse t F r s = 6 * sideChange t i F r s := by
  have eq (j : Index) (a : j ∈ side t) (z : ℝ) (k : z^2 = s^2) :
      F (point t j r z) = F (point t i r s) := by
    have v : 0 < ‖point t i r s‖ := norm_pos (across_above e p s)
    apply same w (norm_pos_iff.mp v)
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [point_norm a,point_norm e,k]
    exact (point_time e r s).trans (point_time a r z).symm
  have f (j : Index) (a : j ∈ side t) :
      loss (across t j F r) s = 2 * sideChange t i F r s := by
    have y : across t j F r 0 = F (spine t r) := by rw [across,zero_smul,add_zero]
    rw [loss,y]
    change 2*_ - F (point t j r s) - F (point t j r (-s)) = _
    rw [eq j a s rfl,eq j a (-s) (neg_sq s),sideChange]
    ring
  rw [transverse,Finset.sum_congr rfl f,Finset.sum_const,card_side,nsmul_eq_mul]
  push_cast
  ring

variable (h : Balance t F P) (a : PositiveTime t F)
  (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
  (u : ∀ z, 0 < z → b < value t F z)
local notation "A" => system h a m l u

theorem raw_moments (w : Covariant t F) (e : i ∈ side t) (p : 0 < r) (v : 0 ≤ s) :
    6 * sideChange t i F r s ≤ s^2 * (A).spatialSecond r ∧
    s^2 * (A).spatialSecond r - s^4 * (A).spatialFourth r/12 ≤
      6 * sideChange t i F r s := by
  have j := (transverse_bounds h.regular a p v).2
  rw [raw_transverse w e p s,show L t F (spine t r) = -(A).spatialSecond r from
    second_system_eq h a m l u p,neg_neg,show L t (L t F) (spine t r) = (A).spatialFourth r
      from fourth_system_eq h a m l u p] at j
  exact j

theorem single_scale (w : Covariant t F) (e : i ∈ side t)
    (pos : ∀ z, 0 < z → 0 < (A).second z) (anti : AntitoneOn (A).curvatureRate (Ioi 0))
    (p : 0 < r) (v : 0 < s) (d : 0 ≤ q)
    (k : sideChange t i F r (2*s) ≤ q * sideChange t i F r s) :
    4-q ≤ 12*(s^2/r)*((A).curvatureRate r + 1/r) := by
  apply (A).scale_bound pos anti p v
  have y := (raw_moments h a m l u w e p (show 0 ≤ 2*s by positivity)).2
  have z := mul_le_mul_of_nonneg_left (raw_moments h a m l u w e p v.le).1 d
  linarith only [y,z,k]

end
end Theory.WilsonLaplace.Quartic
