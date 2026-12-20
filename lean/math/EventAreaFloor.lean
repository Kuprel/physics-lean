import math.EventAreaRate

/-!
# A lower bound from two unequal clocks

For any trial squared radius L above the horizon the mass growth
between L and an outer point is at most the weighted density at
that point times a logarithm. A universal linear majorant for
the logarithm removes the unknown point from the final test.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital

private theorem log_limit {x t : ℝ} (p : 0 < x) (h : 0 < t) :
    log x - log t ≤ 0.368*(x/t) := by
  have y := div_pos p h
  have z := log_le_sub_one_of_pos (div_pos y (exp_pos 1))
  rw [log_div y.ne' (exp_pos _).ne',log_exp,log_div p.ne' h.ne'] at z
  have w : x/t / exp 1 ≤ 0.368*(x/t) := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left exp_one_gt_d9.le y.le,y]
  linarith

namespace Exterior
variable (G : Exterior) {x y t : ℝ}

theorem mass_growth (n : G.Dominant) (h : G.h ≤ t) (a : t < x) :
    G.massSq x - G.massSq t ≤ (log x - log t)*(x*G.D x) := by
  have p := G.hh.trans_le h
  obtain ⟨u,k,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G.massSq
    (fun r => (1-G.F r)*G.D r) a
    (fun _ v => (G.mass_change (h.trans v.1)).continuousAt.continuousWithinAt)
    (fun _ v => G.mass_change (h.trans v.1.le)) log (fun r => r⁻¹)
    (fun _ v => (hasDerivAt_log (p.trans_le v.1).ne').continuousAt.continuousWithinAt)
    (fun _ v => hasDerivAt_log (p.trans v.1).ne')
  have o := p.trans k.1
  have m : u*G.D u ≤ x*G.D x :=
    G.weighted_monotone n (h.trans k.1.le) (h.trans a.le) k.2.le
  have f : 0 ≤ G.F u := by
    have z := (G.strict_support le_rfl (h.trans_lt k.1)).2
    rw [G.horizon,line,Q] at z
    linarith only [z,mul_pos (sub_pos.mpr (h.trans_lt k.1)) (G.rising _ (h.trans k.1.le))]
  have s : (1-G.F u)*(u*G.D u) ≤ x*G.D x :=
    (mul_le_of_le_one_left (mul_nonneg o.le (n.1.1 u (h.trans k.1.le)))
      (by linarith)).trans m
  have r := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr (log_le_log p a.le))
  have w := congrArg (fun v : ℝ => v*u) e
  rw [mul_assoc _ u⁻¹ u,inv_mul_cancel₀ o.ne',mul_one] at w
  linarith only [r,w]

theorem mass_trial (n : G.Dominant) (h : G.h ≤ t) (a : G.h ≤ x) :
    G.massSq x ≤ t + (0.276/t)*G.rate x := by
  have p := G.hh.trans_le h
  have v := G.hh.trans_le a
  have r := G.rate_nonneg n.1.1 a
  rcases le_or_gt x t with k|k
  · exact ((G.mass_le a).trans k).trans (le_add_of_nonneg_right (by positivity))
  have l := mul_le_mul_of_nonneg_right (log_limit v p)
    (mul_nonneg v.le (n.1.1 x a))
  have b : 0.368*(x/t)*(x*G.D x) ≤ (0.276/t)*G.rate x := by
    field_simp
    linarith only [G.rate_controls_density n.1.1 a]
  linarith only [G.mass_growth n h k,G.mass_le h,l,b]

theorem trial (n : G.Dominant) (a : G.p < x) (b : x < y) (h : G.h ≤ t) :
    G.upper x ≤ t + (G.A x+0.276/t)*((G.upper y-G.upper x)/(G.A x-G.A y)) := by
  obtain ⟨u,v,e⟩ := G.intermediate a b
  have o := (G.hp.trans a).le
  have w := o.trans v.1.le
  have c := mul_le_mul_of_nonneg_right (G.anti o w v.1).le (G.rate_nonneg n.1.1 w)
  rw [← e]
  linarith only [c,G.upper_mono n.1.1 a v.1.le,G.mass_trial n h w,
    G.rate_controls_gap n.1.1 w]

end Exterior

def size (p : Snapshot) := areaLimit (slope p) (intercept p)
def spread (p r : Snapshot) := (size r-size p)/(slope p-slope r)

def Above (p r : Snapshot) (t : ℝ) :=
  t+(slope p+0.276/t)*spread p r < size p

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j : E} {t : ℝ}

theorem size_eq (i : E) : size (P i) = G.upper (f.x i) := by
  rw [size,f.slope_eq,f.intercept_eq,Exterior.upper]

include f in
theorem area_interval (n : G.Dominant) (b : slope (P j) < slope (P i))
    (d : Above (P i) (P j) t) :
    4*π*t < G.area ∧ G.area ≤ 4*π*size (P i) := by
  refine ⟨?_,f.area_upper n.1.1 i⟩
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 4*π)
  by_contra! k
  rw [Above,spread,f.size_eq,f.size_eq,f.slope_eq,f.slope_eq] at d
  exact (not_lt.mpr (G.trial n (f.outer i) (f.order.mp b) k)) d

end Fits
end
end Theory.EventGeometry.Spherical
