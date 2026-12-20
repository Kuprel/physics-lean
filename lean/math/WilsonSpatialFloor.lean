import math.WilsonRemainderRate

/-!
# A relative estimate that still detects the fourth moment at zero rate

Divide the fourth-order error by U(t), which is positive for every
positive t. Its radial variation is bounded by the logarithmic decay
of the axial curvature and an explicit inverse-time term.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real
variable (A : Data) {s t r m : ℝ}

theorem radialU_diff (p : 0 < r) :
    HasDerivAt A.radialU (-(A.third r/r^2 + 3/r*A.radialU r)) r := by
  apply ((A.radialK_diff p).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero _ p.ne')).congr_deriv
  simp only [radialU,Pi.pow_apply]
  norm_num
  field_simp
  linarith only [A.third_eq p]

variable (pos : ∀ x, 0 < x → 0 < A.second x)
  (anti : AntitoneOn A.curvatureRate (Ioi 0))

include pos in
theorem u_pos (p : 0 < t) : 0 < A.radialU t :=
  div_pos ((pos t p).trans_le (A.radialK_bounds p).1) (sq_pos_of_pos p)

include pos anti in
theorem u_close (p : 0 < t) (b : t ≤ r) :
    (1-(A.curvatureRate t+3/t)*(r-t))*A.radialU t ≤ A.radialU r := by
  let c := (A.curvatureRate t+3/t)*A.radialU t
  have w : MonotoneOn (fun x => A.radialU x + x*c) (Ici t) := by
    apply rising_from (d:=fun x => -(A.third x/x^2+3/x*A.radialU x)+1*c)
      (fun x a => (A.radialU_diff (p.trans_le a)).add ((hasDerivAt_id' x).mul_const c))
    intro x a
    have q := p.trans_le a
    have v := A.u_pos pos q
    have u := A.curvatureRate_pos (pos x q) q
    have j : A.third x / x^2 ≤ A.curvatureRate x * A.radialU x := by
      rw [radialU,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg x)
      apply le_trans _ (mul_le_mul_of_nonneg_left (A.radialK_bounds q).1 u.le)
      exact (div_mul_cancel₀ _ (pos x q).ne').symm.le
    have k : (A.curvatureRate x+3/x)*A.radialU x ≤ c :=
      mul_le_mul (add_le_add (anti p q a) (div_le_div_of_nonneg_left (by norm_num) p a))
        (A.radialU_anti p q a) v.le (add_nonneg (A.curvatureRate_pos (pos t p) p).le
          (by positivity))
    linarith only [j,k]
  have y := w (mem_Ici.mpr le_rfl) b b
  unfold c at y
  linarith only [y]

def widthIndex (t : ℝ) := A.radialK t / A.radialQ t

include pos anti in
theorem width_eight (p : 0 < t) : 8 ≤ A.widthIndex t := by
  have q : 0 < A.radialQ t := div_pos (A.x_positive pos anti p) p
  rw [widthIndex,le_div_iff₀ q,radialK]
  exact le_add_of_nonneg_left (A.subharmonic _ p)

variable {T S : ℕ → ℝ}

include pos anti in
theorem relative_remainder (a : Tendsto T atTop atTop)
    (k : Tendsto (fun n => A.curvatureRate (T n)) atTop (𝓝 m))
    (u : ∀ᶠ n in atTop, 0 < S n)
    (y : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 0)) :
    Tendsto (fun n => A.remainder (T n) (S n) / (S n ^ 4 * A.radialU (T n)))
      atTop (𝓝 (21/40)) := by
  let R := fun n => radius (T n) (S n)
  have e := a.eventually (eventually_gt_atTop 0)
  have d : Tendsto (fun n => R n - T n) atTop (𝓝 0) := by
    have z := (radius_limits (R:=R) (S:=fun n => S n ^ 2) a y
      (e.mono fun n p => ⟨p,radius_left p _,radius_sq _ _⟩)).1
    simpa only [zero_div] using z
  have l := (((k.add ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop a)).mul d).const_sub
    1).const_mul (21/40:ℝ)
  rw [mul_zero,sub_zero,mul_one] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [e,u] with n p w
    have h := A.u_pos pos p
    rw [le_div_iff₀ (by positivity)]
    have j := A.u_close pos anti p (radius_left p (S n))
    apply le_trans _ (A.remainder_bounds p (S n)).1
    dsimp only [R]
    linarith only [mul_le_mul_of_nonneg_left j (show 0 ≤ S n ^ 4 by positivity)]
  filter_upwards [e,u] with n p w
  have h := A.u_pos pos p
  rw [div_le_iff₀ (by positivity)]
  linarith only [(A.remainder_bounds p (S n)).2]


include pos anti in
theorem relative_defect (floorRate : ∀ x, 0 < x → m ≤ A.curvatureRate x)
    (v : 0 ≤ m) (a : Tendsto T atTop atTop)
    (k : Tendsto (fun n => A.curvatureRate (T n)) atTop (𝓝 m))
    (u : ∀ᶠ n in atTop, 0 < S n)
    (y : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 0)) :
    Tendsto (fun n => T n * A.doublingDefect (T n) (S n) / A.widthIndex (T n))
      atTop (𝓝 (27/5)) := by
  have w : Tendsto (fun n => (2*S n)^2/T n) atTop (𝓝 0) := by
    have h := y.const_mul 4
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have x := A.relative_remainder pos anti a k u y
  have b := A.relative_remainder pos anti a k
    (S:=fun n => 2*S n) (u.mono fun _ p => mul_pos (by norm_num) p) w
  have c := A.scaled_side_limit pos anti floorRate v a k u y
  have l := ((b.const_mul 16).sub (x.const_mul 4)).div c (by norm_num)
  rw [show (16*(21/40:ℝ)-4*(21/40))/(7/6) = 27/5 by norm_num] at l
  apply l.congr'
  filter_upwards [a.eventually (eventually_gt_atTop 0),u,
    c.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 7/6))] with n p q e
  have z : 0 < A.radialQ (T n) := div_pos (A.x_positive pos anti p) p
  have h := (pos _ p).trans_le (A.radialK_bounds p).1
  have j : 0 < A.Y (T n) - A.response (T n) (S n) := by
    rwa [scaledSide,lt_div_iff₀ (by positivity),zero_mul] at e
  simp only [Pi.div_apply,doublingDefect,scaledSide,widthIndex,radialU,remainder]
  field_simp
  ring

end
end Theory.WilsonInvariant.Data
