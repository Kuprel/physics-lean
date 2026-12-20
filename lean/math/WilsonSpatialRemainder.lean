import math.WilsonSingleScale

/-!
# Fourth-order remainder of a spatial energy difference

Write Q = X/r and U = (Y'' + Q)/r². Integrating the elementary
bounds on Q' and Y' gives a two-sided estimate with the same
coefficient at both endpoints. This avoids expanding a small
difference of two approximations with uncontrolled errors.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real

variable (A : Data) {t r s : ℝ}

def radialU (r : ℝ) := A.radialK r / r^2

theorem radialU_anti : AntitoneOn A.radialU (Ioi 0) := by
  have m : AntitoneOn A.radialK (Ioi 0) := by
    apply WilsonRadial.decreasing (d:=fun r => -A.B r - 8*A.radialK r/r)
      (fun r p => A.radialK_diff p)
    intro r p
    have v := p
    have w := (A.curvature_nonneg v).trans (A.radialK_bounds v).1
    exact sub_nonpos.mpr ((neg_nonpos.mpr (A.decline v)).trans (by positivity))
  intro x p y q h
  have a := mem_Ioi.mp p
  have d := mem_Ioi.mp q
  exact (div_le_div_of_nonneg_right (m p q h) (sq_nonneg y)).trans
    (div_le_div_of_nonneg_left ((A.curvature_nonneg a).trans (A.radialK_bounds a).1)
      (by positivity) (pow_le_pow_left₀ a.le h 2))

private theorem compare_interval {f g v w : ℝ → ℝ}
    (b : t ≤ r) (h : ∀ u, t ≤ u → HasDerivAt f (v u) u)
    (k : ∀ u, t ≤ u → HasDerivAt g (w u) u)
    (e : ∀ u, t ≤ u → u ≤ r → v u ≤ w u) :
    f r - f t ≤ g r - g t := by
  have y : MonotoneOn (fun u => g u - f u) (Icc t r) := by
    have d (u : ℝ) (a : t ≤ u) := (k u a).sub (h u a)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => w u - v u) (convex_Icc t r)
      (fun u p => (d u p.1).continuousAt.continuousWithinAt)
      (fun u p => (d u (interior_subset p).1).hasDerivWithinAt)
      (fun u p => sub_nonneg.mpr (e u (interior_subset p).1 (interior_subset p).2))
  linarith only [y (left_mem_Icc.mpr b) (right_mem_Icc.mpr b) b]

private theorem quad_deriv (a u : ℝ) :
    HasDerivAt (fun x => a*x^2/2) (u*a) u := by
  convert (((hasDerivAt_id' u).pow 2).const_mul a).div_const 2 using 1 <;> try rfl
  norm_num
  ring

private theorem q_deriv (p : 0 < r) :
    HasDerivAt (fun x => -A.radialQ x) (r*A.radialU r) r := by
  apply (A.radialQ_diff p).neg.congr_deriv
  rw [radialU]
  field_simp

theorem q_interval (p : 0 < t) (b : t ≤ r) :
    (r^2-t^2)/2*A.radialU r ≤ A.radialQ t - A.radialQ r ∧
    A.radialQ t - A.radialQ r ≤ (r^2-t^2)/2*A.radialU t := by
  have f (u : ℝ) (j : t ≤ u) := A.q_deriv (p.trans_le j)
  have w := p.trans_le b
  constructor
  · have k := compare_interval b (fun u _ => quad_deriv (A.radialU r) u) f
      (fun _ j e => mul_le_mul_of_nonneg_left (A.radialU_anti (p.trans_le j) w e)
        (p.trans_le j).le)
    linarith only [k]
  have k := compare_interval b f (fun u _ => quad_deriv (A.radialU t) u)
    (fun _ j _ => mul_le_mul_of_nonneg_left (A.radialU_anti p (p.trans_le j) j)
      (p.trans_le j).le)
  linarith only [k]

private theorem fourth_deriv (a t u : ℝ) :
    HasDerivAt (fun x => (x^2-t^2)^2/8*a) (u*((u^2-t^2)/2*a)) u := by
  convert (((((hasDerivAt_id' u).pow 2).sub_const (t^2)).pow 2).div_const 8).mul_const a
    using 1 <;> try rfl
  norm_num
  ring

theorem y_interval (p : 0 < t) (b : t ≤ r) :
    (r^2-t^2)^2/8*A.radialU r ≤ A.Y r - A.Y t + (r^2-t^2)/2*A.radialQ t ∧
    A.Y r - A.Y t + (r^2-t^2)/2*A.radialQ t ≤ (r^2-t^2)^2/8*A.radialU t := by
  have f (u : ℝ) (j : t ≤ u) :
      HasDerivAt (fun x => A.Y x + A.radialQ t*x^2/2)
        (u*(A.radialQ t-A.radialQ u)) u := by
    have a := p.trans_le j
    apply ((A.dy u a).add (quad_deriv (A.radialQ t) u)).congr_deriv
    rw [radialQ,radialQ]; field_simp; ring
  constructor
  · have k := compare_interval b (fun u _ => fourth_deriv (A.radialU r) t u) f (by
      intro u j e
      apply mul_le_mul_of_nonneg_left _ (p.trans_le j).le
      apply le_trans _ (A.q_interval p j).1
      exact mul_le_mul_of_nonneg_left (A.radialU_anti (p.trans_le j) (p.trans_le b) e)
        (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p.le j 2)) (by norm_num)))
    linarith only [k]
  have k := compare_interval b f (fun u _ => fourth_deriv (A.radialU t) t u)
    (fun _ j _ => mul_le_mul_of_nonneg_left (A.q_interval p j).2 (p.trans_le j).le)
  linarith only [k]


theorem radius_left (p : 0 < t) (s : ℝ) : t ≤ radius t s :=
  (sq_le_sq₀ p.le (radius_pos p s).le).mp (by rw [radius_sq]; linarith [sq_nonneg s])

theorem profile_raw (p : 0 < t) (s : ℝ) :
    A.response t s = A.Y (radius t s) - 2/3*s^2*A.radialQ (radius t s) +
      s^4/15*A.radialU (radius t s) := by
  have v := radius_pos p s
  rw [response,field,first,curvature,radialU,radialK_eq,radialQ]
  rw [show t^2 = radius t s ^ 2 - s^2 by rw [radius_sq,add_sub_cancel_right]]
  field_simp
  ring

def remainder (t s : ℝ) :=
  7/6*s^2*A.radialQ t - (A.Y t - A.response t s)

theorem remainder_bounds (p : 0 < t) (s : ℝ) :
    21/40*s^4*A.radialU (radius t s) ≤ A.remainder t s ∧
      A.remainder t s ≤ 21/40*s^4*A.radialU t := by
  have e := radius_left p s
  have v := A.y_interval p e
  have y := A.q_interval p e
  rw [radius_sq,add_sub_cancel_left] at v y
  rw [remainder,A.profile_raw p]
  constructor
  · linarith only [v.1,mul_le_mul_of_nonneg_left y.1 (sq_nonneg s)]
  linarith only [v.2,mul_le_mul_of_nonneg_left y.2 (sq_nonneg s),
    mul_le_mul_of_nonneg_left (A.radialU_anti p (radius_pos p s) e)
      (show 0 ≤ s^4 by positivity)]

end
end Theory.WilsonInvariant.Data
