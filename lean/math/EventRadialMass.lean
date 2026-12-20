import math.EventRadialMatter

/-!
# A horizon bound with an independent radial coefficient

The free factor is defined only on the open exterior. Its behavior
at the inner zero is not supplied. Combine two stress inequalities
to bound it near the zero, then apply the spherical mass identity.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics

variable {G : Exterior} (U : Factor G) {r : ℝ}

def mass (r : ℝ) := r * (1-U.D r * G.F (r^2))

theorem mass_change (p : √G.h < r) : HasDerivAt U.mass (U.density r) r := by
  have a := (G.first _ (inside p).le).comp (h:=fun s => s^2) r ((hasDerivAt_id' r).pow 2)
  apply ((hasDerivAt_id' r).mul (((U.deriv _ p).mul a).const_sub 1)).congr_deriv
  simp only [density,pressure,Function.comp_apply,Pi.mul_apply]
  ring

theorem mass_increases (n : U.Dominant) : MonotoneOn U.mass (Ioi (√G.h)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ p => (U.mass_change p).continuousAt.continuousWithinAt
  · exact fun _ p => (U.mass_change (interior_subset p)).differentiableAt.differentiableWithinAt
  intro r h
  have p : √G.h < r := interior_subset h
  rw [(U.mass_change p).deriv]
  exact (n r p).1

theorem estimate (n : U.Dominant) (p : √G.h < r) :
    2*U.D r*(r^2*G.A (r^2)-G.F (r^2)) < 1 := by
  let y := r^2*G.A (r^2)
  let m := y-G.F (r^2)
  have t := radial_pos p
  have a : 0 < y := mul_pos (sq_pos_of_pos t) (G.rising _ (inside p).le)
  have d := U.pos _ p
  have v := lapse_pos p
  change 2*U.D r*m < 1
  rcases le_total m 0 with b|b
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) b) zero_lt_one
  have k := (abs_le.mp (n r p).2.1).2
  have u := (abs_le.mp (n r p).2.2).1
  have e : G.F (r^2)*(U.density r+U.transverse r) + m*(U.density r-U.pressure r)/2 =
      y*(1-2*U.D r*m) + 2*G.F (r^2)*U.D r*r^4*G.J (r^2) := by
    unfold density pressure transverse m y
    ring
  have w := mul_neg_of_pos_of_neg
    (show 0 < 2*G.F (r^2)*U.D r*r^4 by positivity) (G.falling _ (inside p).le)
  apply (mul_lt_mul_iff_right₀ a).mp
  linarith only [e,w,mul_nonneg b (sub_nonneg.mpr k),
    mul_nonneg v.le (show 0 ≤ U.density r+U.transverse r by linarith only [u])]

theorem tends_zero (n : U.Dominant) :
    Tendsto (fun r => U.D r * G.F (r^2)) (𝓝[>] (√G.h)) (𝓝 0) := by
  let m (r : ℝ) := 2*(r^2*G.A (r^2)-G.F (r^2))
  have s : Tendsto (fun r : ℝ => r^2) (𝓝[>] (√G.h)) (𝓝 G.h) := by
    have e : Tendsto (fun x => x) (𝓝[>] (√G.h)) (𝓝 (√G.h)) := tendsto_id.mono_left nhdsWithin_le_nhds
    have w := e.pow 2
    rw [sq_sqrt G.hh.le] at w
    exact w
  have u := (G.first _ le_rfl).continuousAt.tendsto.comp s
  have k := (G.second _ le_rfl).continuousAt.tendsto.comp s
  rw [G.horizon] at u
  have j := G.rising _ (le_refl G.h)
  have b : 0 < 2*(G.h*G.A G.h-0) := by rw [sub_zero]; exact mul_pos (by norm_num) (mul_pos G.hh j)
  have v : Tendsto m (𝓝[>] (√G.h)) (𝓝 (2*(G.h*G.A G.h-0))) := ((s.mul k).sub u).const_mul 2
  have w := u.div v b.ne'
  rw [zero_div] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · filter_upwards [eventually_mem_nhdsWithin] with r p
    exact (mul_pos (U.pos _ p) (lapse_pos p)).le
  · filter_upwards [eventually_mem_nhdsWithin,v.eventually (lt_mem_nhds b)] with r p q
    change U.D r * G.F (r^2) ≤ G.F (r^2) / m r
    rw [le_div_iff₀ q]
    have g : U.D r*m r ≤ 1 := by unfold m; linarith only [U.estimate n p]
    rw [mul_right_comm]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right g (lapse_pos p).le)

theorem tends_mass (n : U.Dominant) : Tendsto U.mass (𝓝[>] (√G.h)) (𝓝 (√G.h)) := by
  have e : Tendsto (fun x => x) (𝓝[>] (√G.h)) (𝓝 (√G.h)) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold mass
  simpa only [sub_zero,mul_one] using e.mul ((U.tends_zero n).const_sub 1)

theorem bound (n : U.Dominant) (p : √G.h < r) : √G.h ≤ U.mass r := by
  apply le_of_tendsto (U.tends_mass n)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with x a b
  exact U.mass_increases n a p b.le

theorem inverse_lt (n : U.Dominant) (p : √G.h < r) : U.D r * G.F (r^2) < 1 := by
  have k := (sqrt_pos.mpr G.hh).trans_le (U.bound n p)
  rw [mass] at k
  exact sub_pos.mp (pos_of_mul_pos_right k (radial_pos p).le)

theorem allows (n : U.Dominant) (F : Flash G) : U.small F := by
  rw [small,Flash.orbit,G.site_q,Exterior.Q]
  apply lt_trans _ (U.inverse_lt n (F.inner.trans F.span))
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (mul_pos (G.p_pos.trans F.above)
    (G.rising _ (G.hp.trans F.above).le))) (U.at_receiver F)

end
end Theory.EventGeometry.Spherical.Radial.Factor
