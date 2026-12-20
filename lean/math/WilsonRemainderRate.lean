import math.WilsonSpatialRemainder

/-!
# The spatial remainder recovers the energy rate

At any positive displacement with s²/t tending to zero, both radial
endpoints in the fourth-order estimate have the same normalized limit.
The normalizing first derivative is strictly positive even at zero rate.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real

variable (A : Data) {t r s m : ℝ}
variable (pos : ∀ r, 0 < r → 0 < A.second r)
  (anti : AntitoneOn A.curvatureRate (Ioi 0))
  (floorRate : ∀ r, 0 < r → m ≤ A.curvatureRate r)

include pos anti in
theorem x_positive (p : 0 < t) : 0 < A.X t :=
  pos_of_mul_pos_right ((pos _ p).trans_le (A.curvature_cap pos anti p))
    (A.curvatureRate_pos (pos _ p) p).le

theorem x_zero_limit : Tendsto A.X atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A.vanishing_x ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r p using A.down _ p
  filter_upwards [eventually_ge_atTop 1] with r p
  exact le_mul_of_one_le_left (A.down _ (zero_lt_one.trans_le p)) p

include pos floorRate in
theorem curvature_base (p : 0 < t) : m*A.X t ≤ A.second t := by
  have w : AntitoneOn (fun r => A.second r - m*A.X r) (Ici t) := by
    apply falling_from (d:=fun r => -A.third r - m*(-A.second r))
      (fun r b => (A.d_second (p.trans_le b)).sub ((A.dx r (p.trans_le b)).const_mul m))
    intro r b
    have u := p.trans_le b
    have k : m ≤ A.third r / A.second r := floorRate _ u
    linarith only [(le_div_iff₀ (pos r u)).mp k]
  have l := A.second_limit_zero.sub (A.x_zero_limit.const_mul m)
  rw [mul_zero,sub_zero] at l
  apply sub_nonneg.mp
  apply le_of_tendsto l
  filter_upwards [eventually_ge_atTop t] with r b
  exact w (mem_Ici.mpr le_rfl) b b

include pos anti in
theorem x_close (p : 0 < t) (b : t ≤ r) :
    (1-A.curvatureRate t*(r-t))*A.X t ≤ A.X r := by
  have w : MonotoneOn (fun u => A.X u + u*A.second t) (Ici t) := by
    apply rising_from (d:=fun u => -A.second u + 1*A.second t)
      (fun u a => (A.dx u (p.trans_le a)).add ((hasDerivAt_id' u).mul_const (A.second t)))
    intro u a
    linarith only [A.second_falls p (p.trans_le a) a]
  linarith only [w (mem_Ici.mpr le_rfl) b b,mul_le_mul_of_nonneg_left
    (A.curvature_cap pos anti p) (sub_nonneg.mpr b)]

include pos anti in
theorem u_cap (p : 0 < t) :
    t*A.radialU t / A.radialQ t ≤ A.curvatureRate t + 1/t := by
  have v := A.x_positive pos anti p
  rw [radialU,radialK_eq,radialQ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (A.curvature_cap pos anti p) p.le]

include pos anti floorRate in
theorem u_floor (v : 0 ≤ m) (p : 0 < t) (b : t ≤ r) :
    m*(t/r)^2*(1-A.curvatureRate t*(r-t)) ≤ t*A.radialU r / A.radialQ t := by
  have h := p.trans_le b
  have k := A.x_positive pos anti p
  have a : m*((1-A.curvatureRate t*(r-t))*A.X t) ≤ A.radialK r :=
    (mul_le_mul_of_nonneg_left (A.x_close pos anti p b) v).trans
      ((A.curvature_base pos floorRate h).trans (A.radialK_bounds h).1)
  rw [radialU,radialQ]
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_left a (sq_nonneg t)]

def scaledRemainder (t s : ℝ) := t*A.remainder t s/(s^4*A.radialQ t)

include pos anti floorRate in
theorem scaled_bounds (v : 0 ≤ m) (p : 0 < t) (u : 0 < s) :
    let r := radius t s
    21/40 * (m*(t/r)^2*(1-A.curvatureRate t*(r-t))) ≤ A.scaledRemainder t s ∧
    A.scaledRemainder t s ≤ 21/40 * (A.curvatureRate t + 1/t) := by
  have h : 0 < A.radialQ t := div_pos (A.x_positive pos anti p) p
  have a (r : ℝ) :
      21/40 * (t*A.radialU r / A.radialQ t) =
        t*(21/40*s^4*A.radialU r)/(s^4*A.radialQ t) := by field_simp
  obtain ⟨w,y⟩ := A.remainder_bounds p s
  constructor
  · refine (mul_le_mul_of_nonneg_left
      (A.u_floor pos anti floorRate v p (radius_left p s)) (by norm_num : (0:ℝ) ≤ 21/40)).trans ?_
    rw [a]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w p.le) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.u_cap pos anti p)
    (by norm_num : (0:ℝ) ≤ 21/40))
  rw [a]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y p.le) (by positivity)


variable {T S : ℕ → ℝ}

include pos anti floorRate in
theorem scaled_limit (v : 0 ≤ m) (a : Tendsto T atTop atTop)
    (k : Tendsto (fun n => A.curvatureRate (T n)) atTop (𝓝 m))
    (u : ∀ᶠ n in atTop, 0 < S n)
    (y : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 0)) :
    Tendsto (fun n => A.scaledRemainder (T n) (S n)) atTop (𝓝 (21/40*m)) := by
  let R := fun n => radius (T n) (S n)
  have e := a.eventually (eventually_gt_atTop 0)
  have d : Tendsto (fun n => R n - T n) atTop (𝓝 0) := by
    have z := (radius_limits (R:=R) (S:=fun n => S n ^ 2) a y
      (e.mono fun n p => ⟨p,radius_left p _,radius_sq _ _⟩)).1
    simpa only [zero_div] using z
  have f : Tendsto R atTop atTop :=
    tendsto_atTop_mono' atTop (e.mono fun n p => radius_left p (S n)) a
  have j : Tendsto (fun n => T n / R n) atTop (𝓝 1) := by
    have g := (d.div_atTop f).const_sub 1
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards [e] with n p
    have r : 0 < R n := radius_pos p _
    field_simp
    ring
  have lower := (((j.pow 2).const_mul m).mul ((k.mul d).const_sub 1)).const_mul (21/40:ℝ)
  have upper := (k.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop a)).const_mul (21/40:ℝ)
  rw [one_pow,mul_one,mul_zero,sub_zero,mul_one] at lower
  rw [add_zero] at upper
  have h := (e.and u).mono fun n b => A.scaled_bounds pos anti floorRate v b.1 b.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    (h.mono fun _ x => x.1) (h.mono fun _ x => x.2)

def scaledSide (t s : ℝ) := (A.Y t - A.response t s)/(s^2*A.radialQ t)

include pos anti floorRate in
theorem scaled_side_limit (v : 0 ≤ m) (a : Tendsto T atTop atTop)
    (k : Tendsto (fun n => A.curvatureRate (T n)) atTop (𝓝 m))
    (u : ∀ᶠ n in atTop, 0 < S n)
    (y : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 0)) :
    Tendsto (fun n => A.scaledSide (T n) (S n)) atTop (𝓝 (7/6)) := by
  have l := (y.mul (A.scaled_limit pos anti floorRate v a k u y)).const_sub (7/6:ℝ)
  rw [zero_mul,sub_zero] at l
  apply l.congr'
  filter_upwards [a.eventually (eventually_gt_atTop 0),u] with n p q
  have w : 0 < A.radialQ (T n) := div_pos (A.x_positive pos anti p) p
  simp only [scaledSide,scaledRemainder,remainder]
  field_simp
  ring

def doublingDefect (t s : ℝ) :=
  t*(4*(A.Y t - A.response t s) - (A.Y t - A.response t (2*s))) /
    (s^2*(A.Y t - A.response t s))

include pos anti floorRate in
theorem defect_limit (v : 0 ≤ m) (a : Tendsto T atTop atTop)
    (k : Tendsto (fun n => A.curvatureRate (T n)) atTop (𝓝 m))
    (u : ∀ᶠ n in atTop, 0 < S n)
    (y : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 0)) :
    Tendsto (fun n => A.doublingDefect (T n) (S n)) atTop (𝓝 (27/5*m)) := by
  have w : Tendsto (fun n => (2*S n)^2/T n) atTop (𝓝 0) := by
    have h := y.const_mul 4
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have x := A.scaled_limit pos anti floorRate v a k u y
  have b := A.scaled_limit pos anti floorRate v a k
    (S:=fun n => 2*S n) (u.mono fun _ p => mul_pos (by norm_num) p) w
  have c := A.scaled_side_limit pos anti floorRate v a k u y
  have l := ((b.const_mul 16).sub (x.const_mul 4)).div c (by norm_num)
  rw [show (16*(21/40*m)-4*(21/40*m))/(7/6) = 27/5*m by ring] at l
  apply l.congr'
  filter_upwards [a.eventually (eventually_gt_atTop 0),u,
    c.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 7/6))] with n p q e
  have z : 0 < A.radialQ (T n) := div_pos (A.x_positive pos anti p) p
  have j : 0 < A.Y (T n) - A.response (T n) (S n) := by
    rwa [scaledSide,lt_div_iff₀ (by positivity),zero_mul] at e
  simp only [Pi.div_apply,doublingDefect,scaledSide,scaledRemainder,remainder]
  field_simp
  ring

end
end Theory.WilsonInvariant.Data
