import math.EventPassage

/-!
# The critical light ray near the photon sphere

The radial speed of the outgoing critical ray vanishes linearly.
The coefficient uses only the second derivative of the lapse at
the photon sphere. Continuity of that derivative is not needed.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

private theorem quadratic_limit {a b : ℝ} {f g : ℝ → ℝ}
    (u : f a = 0) (v : g a = 0) (p : HasDerivAt f (g a) a)
    (q : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (g x) x) (d : HasDerivAt g b a) :
    Tendsto (fun x => f x/(x-a)^2) (𝓝[>] a) (𝓝 (b/2)) := by
  have sqd (x : ℝ) : HasDerivAt (fun y => (y-a)^2) (2*(x-a)) x := by
    simpa using! ((hasDerivAt_id' x).sub_const a).pow 2
  refine HasDerivAt.lhopital_zero_nhdsGT q (Eventually.of_forall sqd) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (sub_pos.mpr hx).ne'
  · rw [← u]
    exact p.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using! (sqd a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
  · apply ((d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).div_const 2).congr'
    filter_upwards with x
    rw [slope_def_field,v,sub_zero,div_div,mul_comm (x-a)]

variable {G : Exterior} {E L : ℝ}

def changeRate (G : Exterior) (L r : ℝ) := 2*(L^2*G.Q (r^2)/r^3)
def exponent (G : Exterior) (L : ℝ) := √(-2*L^2*G.J G.p)

theorem change_zero (G : Exterior) (L : ℝ) : changeRate G L (√G.p) = 0 := by
  simp [changeRate,sq_sqrt G.p_pos.le,Exterior.Q,G.photon]

theorem change_derivative (G : Exterior) (L : ℝ) :
    HasDerivAt (changeRate G L) (-4*L^2*G.J G.p) (√G.p) := by
  have p := sqrt_pos.mpr G.p_pos
  have v := sq_sqrt G.p_pos.le
  have b : HasDerivAt (fun x => x^2) (2*√G.p) (√G.p) := by
    simpa using! (hasDerivAt_id' (√G.p)).pow 2
  have k := G.intercept_deriv (show G.h ≤ (√G.p)^2 by rw [v]; exact G.hp.le)
  have h := ((k.comp (h:=fun x => x^2) _ b).const_mul (L^2)).div
    ((hasDerivAt_id' (√G.p)).pow 3) (show (√G.p)^3 ≠ 0 by positivity)
  apply (h.const_mul 2).congr_deriv
  simp [v,Exterior.Q,G.photon]
  field_simp
  ring_nf
  all_goals (simp [v]; ring)

theorem critical_squared (k : L^2*G.A G.p = E^2) :
    Tendsto (fun r => (E^2-potential G L r)/(r-√G.p)^2)
      (𝓝[>] (√G.p)) (𝓝 (-2*L^2*G.J G.p)) := by
  have g (r : ℝ) (u : √G.h < r) :
      HasDerivAt (fun y => E^2-potential G L y) (changeRate G L r) r := by
    apply ((potential_rate L u).const_sub (E^2)).congr_deriv
    unfold changeRate
    ring
  rw [show -2*L^2*G.J G.p = (-4*L^2*G.J G.p)/2 by ring]
  apply quadratic_limit (g:=changeRate G L) _ (change_zero G L) (g _ (peak G)) _
    (change_derivative G L)
  · rw [at_peak,k,sub_self]
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact g x ((peak G).trans hx)

theorem exponent_pos (a : 0 < E) (k : L^2*G.A G.p = E^2) : 0 < exponent G L := by
  have h : L ≠ 0 := fun e => by rw [e,zero_pow (by decide),zero_mul] at k; exact (sq_pos_of_pos a).ne k
  exact sqrt_pos.mpr (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero h)) (G.falling _ G.hp.le))

theorem critical_rate (k : L^2*G.A G.p = E^2) :
    Tendsto (fun r => speed G E L r/(r-√G.p)) (𝓝[>] (√G.p)) (𝓝 (exponent G L)) := by
  apply (critical_squared k).sqrt.congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  rw [sqrt_div' _ (sq_nonneg _),sqrt_sq (sub_nonneg.mpr (le_of_lt hx))]
  rfl

end
end Theory.EventGeometry.Spherical.Optics
