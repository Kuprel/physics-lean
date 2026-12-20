import math.EventTwoSkies

/-!
# Bounding both clock locations without a light measurement

The average change of area per unit change of the slope controls
the weighted densities at both clocks. A trial lower bound on the
nearer squared radius then bounds both true squared radii using
only the decoded lines.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Set Real Orbital

namespace Exterior
variable (G : Exterior) {x y : ℝ}

theorem density_change (h : G.h ≤ x) :
    HasDerivAt (fun t => G.D t / t) (-(G.D x + G.T x) / x^2) x := by
  have d := ((G.first x h).const_sub 1).sub
    (((hasDerivAt_id' x).const_mul 2).mul (G.second x h))
  apply (d.div (hasDerivAt_id' x) (G.hh.trans_le h).ne').congr_deriv
  simp only [D,densityTerm,T,pressureTerm,Pi.sub_apply,Pi.mul_apply]
  ring

theorem density_anti (n : G.Weak) : AntitoneOn (fun t => G.D t/t) (Ici G.h) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x h => (G.density_change h).continuousAt.continuousWithinAt
  · exact fun x h => (G.density_change (interior_subset h)).differentiableAt.differentiableWithinAt
  intro x h
  have e : G.h ≤ x := interior_subset h
  rw [(G.density_change e).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (n.2 _ e)) (sq_nonneg _)

theorem density_pair (n : G.Dominant) (a : G.p < x) (b : x < y) :
    let k := (G.upper y-G.upper x)/(G.A x-G.A y)
    4*x^2*G.D x ≤ 3*k ∧ 4*x^3*(G.D y/y) ≤ 3*k := by
  obtain ⟨u,h,e⟩ := G.intermediate a b
  have p := (G.hp.trans a).le
  have q := p.trans h.1.le
  have r := q.trans h.2.le
  have m := G.hh.trans_le p
  have v := m.trans h.1
  have z := v.trans h.2
  have c := G.rate_controls_density n.1.1 q
  have d : x*G.D x ≤ u*G.D u := G.weighted_monotone n p q h.1.le
  have g : G.D y/y ≤ G.D u/u := G.density_anti n.1 q r h.2.le
  dsimp only
  rw [← e]
  constructor
  · have j := mul_le_mul h.1.le d (mul_nonneg m.le (n.1.1 _ p)) v.le
    linarith only [j,c]
  · have j := mul_le_mul (pow_le_pow_left₀ m.le h.1.le 3) g
      (div_nonneg (n.1.1 _ r) z.le) (pow_nonneg v.le _)
    rw [show u^3*(G.D u/u) = u^2*G.D u by field_simp] at j
    linarith only [j,c]

end Exterior

private theorem cubic {x y z a : ℝ} (m : 0 < x) (k : x ≤ y) (p : 0 < a) (d : 3*y*a ≤ z) :
    x*(z-x*a)^2 ≤ y*(z-y*a)^2 := by
  have b := mul_pos (m.trans_le k) p
  have h := mul_le_mul_of_nonneg_right k p.le
  have v := mul_nonneg (show 0 ≤ z-y*a by linarith) (sub_nonneg.mpr d)
  have e := mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr k))
    (show 0 ≤ 2*z-a*(x+2*y) by linarith)
  linarith only [mul_nonneg (sub_nonneg.mpr k) (add_nonneg v e)]

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
  {i j : E} {r : ℝ}

theorem bounds_from_clocks (n : G.Dominant) (b : slope (P j) < slope (P i)) :
    4*(f.x i)^2 * G.D (f.x i) ≤ 3*spread (P i) (P j) ∧
    4*(f.x i)^3 * (G.D (f.x j)/f.x j) ≤ 3*spread (P i) (P j) := by
  rw [spread,f.size_eq,f.size_eq,f.slope_eq,f.slope_eq]
  exact G.density_pair n (f.outer i) (f.order.mp b)

theorem further (n : G.Nonnegative) (i : E)
    (a : 3*r*slope (P i) ≤ 1-intercept (P i))
    (b : r*(1-intercept (P i)-r*slope (P i))^2 < G.h) : r < f.x i := by
  have p := G.hh.trans_le (f.inside i)
  have h := G.mass_monotone n (show G.h ∈ Ici G.h by simp) (f.inside i) (f.inside i)
  rw [G.at_horizon] at h
  rw [f.slope_eq,f.intercept_eq] at a b
  by_contra! k
  have z := cubic p k (G.rising _ (f.inside i)) a
  rw [Exterior.Q,show 1-(G.F (f.x i) - f.x i*G.A (f.x i))-f.x i*G.A (f.x i) =
      1-G.F (f.x i) by ring] at z
  rw [Exterior.Q] at b
  exact (not_lt.mpr (h.trans z)) b

theorem density_eq (i : E) :
    G.D (f.x i) = 1-intercept (P i)-3*f.x i*slope (P i) := by
  rw [G.density_identity,f.intercept_eq,f.slope_eq]

theorem trial_pair (n : G.Dominant) (b : slope (P j) < slope (P i))
    (p : 0 < r) (h : r ≤ f.x i) :
    4*r^2 * G.D (f.x i) ≤ 3*spread (P i) (P j) ∧
    4*r^3 * (G.D (f.x j)/f.x j) ≤ 3*spread (P i) (P j) := by
  obtain ⟨a,c⟩ := f.bounds_from_clocks n b
  have d := G.hh.trans_le (f.inside j)
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ p.le h 2) (by norm_num)) (n.1.1 _ (f.inside i))).trans a,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.le h 3) (by norm_num))
        (div_nonneg (n.1.1 _ (f.inside j)) d.le)).trans c⟩

end Fits
end
end Theory.EventGeometry.Spherical
