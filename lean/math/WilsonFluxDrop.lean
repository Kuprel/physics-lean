import math.WilsonCrossing

/-!
# Localizing a negative response by differentiating the radial comparison

At spatial radius s the sign of the derivative of the weighted triple
is the sign of the time difference of 5Y(r) - s² X(r)/r. Taking that
difference by the mean value theorem gives a pointwise angular test.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real

variable (A : Data) {t s r : ℝ}

/-- The same weighted derivative estimate that gives the power six for
the centered pair also applies to its Laplacian. -/
theorem lap_slope (p : 0 < r) : 6*A.L r ≤ r * A.B r := by
  have m : AntitoneOn (fun u => u*A.B u - 6*A.L u) (Ioi 0) := by
    refine WilsonRadial.decreasing (d:=fun u => -(u * A.Z u)) ?_ fun u q =>
      neg_nonpos.mpr (mul_nonneg q.le (A.second_pos q))
    intro u q
    convert ((hasDerivAt_id' u).mul (A.db u q)).sub ((A.dl u q).const_mul 6) using 1 <;> try rfl
    field_simp
    ring
  have b : -(6*0) ≤ r*A.B r - 6*A.L r := by
    refine le_of_tendsto ((A.lap_zero.const_mul 6).neg) ?_
    filter_upwards [eventually_ge_atTop r] with u q
    have v := p.trans_le q
    exact le_trans (by linarith only [mul_nonneg v.le (A.decline v)]) (m p v q)
  linarith only [b]

def radialQ (r : ℝ) := A.X r / r
def radialK (r : ℝ) := A.L r + 8 * A.radialQ r

theorem radialQ_diff (p : 0 < r) :
    HasDerivAt A.radialQ (-(A.radialK r)/r) r := by
  convert (A.dx r p).div (hasDerivAt_id' r) p.ne' using 1 <;> try rfl
  unfold radialK radialQ
  field_simp
  ring

theorem radialK_diff (p : 0 < r) :
    HasDerivAt A.radialK (-A.B r - 8*A.radialK r/r) r := by
  convert (A.dl r p).add ((A.radialQ_diff p).const_mul 8) using 1 <;> try rfl
  ring

def fluxCore (s t : ℝ) := 5*A.Y (radius s t) - s^2*A.radialQ (radius s t)

def fluxFirst (s t : ℝ) :=
  let r := radius s t
  t * (-5*A.radialQ r + s^2 * (A.radialK r / r^2))

def angularBend (r w : ℝ) :=
  (5 - 14*w + 10*w^2)*A.radialK r - 5*A.radialQ r - w*(1-w)*(r*A.B r)

theorem fluxCore_diff (q : 0 < s) (t : ℝ) :
    HasDerivAt (A.fluxCore s) (A.fluxFirst s t) t := by
  have a := radius_pos q t
  have d := radius_diff q t
  convert (((A.dy _ a).comp t d).const_mul 5).sub
    (((A.radialQ_diff a).comp t d).const_mul (s^2)) using 1 <;> try rfl
  simp only [fluxFirst,radialQ]
  field_simp
  ring

theorem fluxFirst_diff (q : 0 < s) (t : ℝ) :
    HasDerivAt (A.fluxFirst s)
      (A.angularBend (radius s t) (s^2 / radius s t ^ 2)) t := by
  have a := radius_pos q t
  have d := radius_diff q t
  convert (hasDerivAt_id' t).mul ((((A.radialQ_diff a).comp t d).const_mul (-5)).add
    ((((A.radialK_diff a).comp t d).div (d.pow 2) (pow_ne_zero _ a.ne')).const_mul (s^2)))
    using 1 <;> try rfl
  simp only [angularBend,Pi.add_apply,Pi.div_apply,Pi.pow_apply,Function.comp_apply]
  field_simp
  ring_nf
  rw [show t^2 = radius s t ^ 2 - s^2 by rw [radius_sq,add_sub_cancel_left]]
  ring


/-- A mean value point for a second difference, with the derivative
assumptions restricted to the interval on which the difference is taken. -/
theorem triple_mvt {f g k : ℝ → ℝ}
    (a : ∀ u, t ≤ u → HasDerivAt f (g u) u)
    (b : ∀ u, t ≤ u → HasDerivAt g (k u) u) :
    ∃ u ∈ Ioo t (t+2), change f t = k u := by
  let v := fun u => f u - f (u+1)
  let d := fun u => g u - g (u+1)
  have e (u : ℝ) (j : t ≤ u) : HasDerivAt v (d u) u := by
    simpa only [mul_one] using! (a _ j).sub
      ((a (u+1) (by linarith)).comp u ((hasDerivAt_id' u).add_const 1))
  obtain ⟨x,h,y⟩ := exists_hasDerivAt_eq_slope v d (lt_add_one t)
    (fun r z => (e r z.1).continuousAt.continuousWithinAt) (fun r z => e r z.1.le)
  obtain ⟨u,c,l⟩ := exists_hasDerivAt_eq_slope g k (lt_add_one x)
    (fun r z => (b r (h.1.le.trans z.1)).continuousAt.continuousWithinAt)
    (fun r z => b r (h.1.trans z.1).le)
  refine ⟨u,⟨h.1.trans c.1,by linarith only [c.2,h.2]⟩,?_⟩
  simp only [add_sub_cancel_left,div_one,v,d,show t+1+1 = t+2 by ring] at y l
  unfold change
  linarith only [y,l]

/-- A time difference of the primitive is a single angular expression
at an intermediate time. All three measurements use the same s. -/
theorem core_bend (q : 0 < s) (t : ℝ) :
    ∃ u ∈ Ioo t (t+2), change (A.fluxCore s) t =
      A.angularBend (radius s u) (s^2 / radius s u ^ 2) := by
  exact triple_mvt (fun u _ => A.fluxCore_diff q u) (fun u _ => A.fluxFirst_diff q u)

theorem flux_change (t s : ℝ) :
    delta A.flux t s = s^3 * change (A.fluxCore s) t := by
  have a (u : ℝ) : A.flux u s = s^3 * A.fluxCore s u := by
    rw [flux,field,first,fluxCore,radialQ,
      show radius u s = radius s u by rw [radius,radius,add_comm]]
    ring
  simp only [delta,change,a]
  ring

theorem mass_change (t s : ℝ) :
    delta A.mass t s = s^5 * delta A.field t s := by
  unfold delta change mass
  ring

theorem mass_change_diff (p : 0 < t) (s : ℝ) :
    HasDerivAt (delta A.mass t) (s^4 * change (A.fluxCore s) t) s := by
  have e := delta_diff (w:=id) (g:=A.flux) (f:=A.mass) (fun _ => A.mass_diff) p s
  rwa [id_eq,A.flux_change,← mul_assoc,← pow_succ'] at e

/-- A negative derivative gives a strict drop right at the given endpoint. -/
theorem drop_of_core (p : 0 < t) (q : 0 < s) (h : change (A.fluxCore s) t < 0) :
    ∃ x ∈ Ioo 0 s, s^5*delta A.field t s < x^5*delta A.field t x := by
  have k := (hasDerivAt_iff_tendsto_slope_left_right.mp (A.mass_change_diff p s)).1
  have b := k.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg (by positivity) h))
  obtain ⟨x,v,y,z⟩ := (b.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds q)).and self_mem_nhdsWithin)).exists
  refine ⟨x,⟨y,z⟩,?_⟩
  rw [slope_def_field,A.mass_change,A.mass_change] at v
  exact sub_pos.mp ((div_neg_iff.mp v).resolve_right
    (fun u => (sub_neg.mpr (mem_Iio.mp z)).not_ge u.2.le)).1

theorem core_of_drop (p : 0 < t) {x : ℝ} (e : x < s)
    (h : s^5*delta A.field t s < x^5*delta A.field t x) :
    ∃ y ∈ Ioo x s, change (A.fluxCore y) t < 0 := by
  rw [← A.mass_change,← A.mass_change] at h
  obtain ⟨y,v,k⟩ := descends e (A.mass_change_diff p) h
  exact ⟨y,v,neg_of_mul_neg_right k (by positivity)⟩

theorem response_of_core (p : 0 < t) (q : 0 < s) {K : ℝ}
    (h : change (A.fluxCore s) t < - (5*K)) :
    ∃ z ∈ Ioo 0 s, delta A.response t z < -K := by
  let U := fun z => delta A.flux t z + 5*z^3*K
  have j (z : ℝ) : HasDerivAt U (15*z^2*(delta A.response t z + K)) z := by
    have e := delta_diff (w:=fun r => 15*r^2) (g:=A.response) (f:=A.flux)
      (fun _ => A.flux_diff) p z
    convert e.add ((((hasDerivAt_id' z).pow 3).const_mul 5).mul_const K) using 1 <;> try rfl
    norm_num
    ring
  have e : U s < U 0 := by
    simp only [U,A.flux_change]
    linarith only [mul_lt_mul_of_pos_left h (pow_pos q 3)]
  obtain ⟨z,v,k⟩ := descends q j e
  exact ⟨z,v,by linarith only [neg_of_mul_neg_right k (by positivity)]⟩

theorem second_eq_radial (r : ℝ) : A.second r = A.L r + 7*A.radialQ r := by
  unfold second radialQ
  ring

theorem radialQ_nonneg (p : 0 < r) : 0 ≤ A.radialQ r := div_nonneg (A.down _ p) p.le

/-- On this cone, each coefficient of L and X/r has negative sign.
The two inequalities give different margins at the inner and outer radii. -/
theorem cone_bend (p : 0 < r) {w : ℝ} (a : 9/19 ≤ w) (b : w ≤ 4/5) :
    A.angularBend r w ≤ -(A.second r / 70) ∧
      (1/2 ≤ w → A.angularBend r w ≤ -(A.second r / 7)) := by
  have l : 5 - 20*w + 16*w^2 ≤ -(1/7) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),b]
  have k : A.angularBend r w ≤
      -(1/7)*A.L r + (35 - 112*w + 80*w^2)*A.radialQ r := by
    have j := mul_le_mul_of_nonneg_left (A.lap_slope p)
      (show 0 ≤ w*(1-w) from mul_nonneg (by linarith) (by linarith))
    unfold angularBend radialK
    linarith only [j,mul_le_mul_of_nonneg_right l (A.subharmonic _ p)]
  rw [A.second_eq_radial]
  constructor
  · have v : 35 - 112*w + 80*w^2 ≤ -(1/10) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),a]
    linarith only [k,mul_le_mul_of_nonneg_right v (A.radialQ_nonneg p),A.subharmonic _ p]
  intro c
  have v : 35 - 112*w + 80*w^2 ≤ -1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr b),c]
  linarith only [k,mul_le_mul_of_nonneg_right v (A.radialQ_nonneg p)]

/-- This estimate holds for the entire interval of spatial radii, starting
at √(9/10) times the last time in the triple. -/
theorem cone_core (a : 2 ≤ t) (q : 0 < s)
    (l : 9*(t+2)^2 ≤ 10*s^2) (h : s ≤ t+2) :
    change (A.fluxCore s) t ≤ -(A.second (radius s (t+2)) / 70) ∧
      (s = t+2 → change (A.fluxCore s) t ≤ -(A.second (radius s (t+2)) / 7)) := by
  obtain ⟨u,k,e⟩ := A.core_bend q t
  have p : 0 < u := by linarith only [k.1,a]
  have d := radius_pos q u
  have v := radius_pos q (t+2)
  have i := pow_le_pow_left₀ p.le k.2.le 2
  have j := pow_le_pow_left₀ q.le
    (show s ≤ 2*u by linarith only [k.1,a,h]) 2
  have f : radius s u ≤ radius s (t+2) := by
    rw [← sq_le_sq₀ d.le v.le,radius_sq,radius_sq]
    linarith only [i]
  have b := A.second_falls d v f
  have o : 9/19 ≤ s^2 / radius s u ^ 2 := by
    rw [le_div_iff₀ (by positivity),radius_sq]
    linarith only [i,l]
  have y : s^2 / radius s u ^ 2 ≤ 4/5 := by
    rw [div_le_iff₀ (by positivity),radius_sq]
    linarith only [j]
  obtain ⟨z,c⟩ := A.cone_bend d o y
  rw [e]
  refine ⟨by linarith only [z,b],fun w => ?_⟩
  have g : 1/2 ≤ s^2 / radius s u ^ 2 := by
    rw [le_div_iff₀ (by positivity),radius_sq,w]
    linarith only [i]
  linarith only [c g,b]

end
end Theory.WilsonInvariant.Data
