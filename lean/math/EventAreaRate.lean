import math.EventTwoClockArea

/-!
# What a difference between two area estimates controls

Cauchy's mean value theorem gives a point between the clocks
where the observed difference quotient is an explicit multiple
of the energy density. Neither the point nor either clock's
position appears in the quotient.
-/
namespace Theory.EventGeometry.Spherical.Exterior
noncomputable section
open Set Real

variable (G : Exterior) {x y : ℝ}

def rate (x : ℝ) := 4*(1-G.Q x)^2*G.D x/(27*G.A x^2)

theorem rate_nonneg (n : G.Nonnegative) (a : G.h ≤ x) : 0 ≤ G.rate x :=
  div_nonneg (mul_nonneg (by positivity) (n _ a)) (by positivity)

theorem intermediate (a : G.p < x) (b : x < y) :
    ∃ u ∈ Ioo x y, G.rate u = (G.upper y-G.upper x)/(G.A x-G.A y) := by
  have w := (G.hp.trans a).le
  obtain ⟨u,h,k⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G.upper
    (fun t => G.weight t * G.D t) b
    (fun _ v => (G.upper_deriv (w.trans v.1)).continuousAt.continuousWithinAt)
    (fun _ v => G.upper_deriv (w.trans v.1.le)) G.A G.J
    (fun t v => (G.second t (w.trans v.1)).continuousAt.continuousWithinAt)
    (fun t v => G.second t (w.trans v.1.le))
  have l : G.weight u * G.D u = -G.J u * G.rate u := by rw [weight,rate]; ring
  rw [l] at k
  have v := G.falling u (w.trans h.1.le)
  have z := G.anti w (w.trans b.le) b
  refine ⟨u,h,?_⟩
  rw [eq_div_iff (sub_pos.mpr z).ne']
  apply mul_left_cancel₀ v.ne
  linarith only [k]

theorem rate_controls_density (n : G.Nonnegative) (v : G.h ≤ x) :
    4*x^2*G.D x ≤ 3*G.rate x := by
  have p := G.hh.trans_le v
  have b := G.rising x v
  have q := n x v
  have eq : 1-G.Q x = G.D x + 3*x*G.A x := by rw [Q,D,densityTerm]; ring
  have m : 3*x*G.A x ≤ 1-G.Q x := by rw [eq]; linarith
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) m 2) q
  rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [e]

theorem rate_controls_gap (n : G.Nonnegative) (v : G.h ≤ x) :
    G.upper x - G.massSq x ≤ G.A x * G.rate x := by
  have a := G.rising x v
  have p := G.hh.trans_le v
  have q := n x v
  have eq : 1-G.Q x = G.D x + 3*x*G.A x := by rw [Q,D,densityTerm]; ring
  have e : 0 ≤ 1-G.Q x - G.D x := by rw [eq]; linarith only [mul_pos p a]
  have z : 0 ≤ 4*(1-G.Q x) + G.D x := by linarith
  have g : G.A x * G.rate x * (27*G.A x) = 4*(1-G.Q x)^2*G.D x := by
    rw [rate]
    field_simp
  apply (mul_le_mul_iff_left₀ (show 0 < 27*G.A x by positivity)).mp
  rw [upper,G.gap_identity v,g]
  linarith only [mul_nonneg (mul_nonneg q e) z]

theorem mass_le (v : G.h ≤ x) : G.massSq x ≤ x := by
  have p := G.hh.trans_le v
  have y := G.bounded x v
  have f : 0 ≤ G.F x := by
    rcases v.eq_or_lt with rfl|k
    · exact G.horizon.ge
    have z := (G.strict_support le_rfl k).2
    rw [G.horizon,line,Q] at z
    linarith only [z,mul_pos (sub_pos.mpr k) (G.rising _ v)]
  rw [massSq]
  exact mul_le_of_le_one_right p.le (by nlinarith)

end
end Theory.EventGeometry.Spherical.Exterior
