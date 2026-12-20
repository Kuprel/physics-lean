import math.EventAngleStability
import math.EventOrbitForecast

/-!
# A finite precision consistency bound for clocks and light

The inputs are two exact candidate fits. If their 42 entries agree
within ε and exceed a common positive floor, the squared sines of the
two orbiting shadow radii agree to the stated tolerance. A third,
noisy report may be used by comparing fits within ε/2 of it.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Real Matrix JacobiEvolution JacobiEvolution.Coupled Full
open scoped Matrix.Norms.Operator

variable {p q : Snapshot} {C D : Circle} {t u d ε s r : ℝ}

theorem Check.equations (h : Check p) :
    Full.Solves p (Full.spin p) ∧
    p.1.B * initialForce p = p.1.A * Full.spin p - Full.spin p * p.1.A - p.2.A := by
  obtain ⟨g,C,t,Q,o,e⟩ := (check_iff _).mp h
  subst p
  have w := solution (t := t) (C.rotating Q o) (C.rotation_skew Q)
  exact ⟨by rw [g.spin_eq w]; exact w,
    Matrix.mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp g.1)⟩

def blockError (d ε : ℝ) := 3*(ε/(d*π))

def tolerance (p : Snapshot) (s r d ε : ℝ) :=
  9*forceError s r (blockError d ε) p.1.A (Full.spin p) (initialForce p) /
    (2*strong (initialForce p))

theorem stability (hp : Check p) (hq : Check q)
    (a : 0 < d) (b : 0 ≤ ε) (l : Tolerance d ε p q)
    (g : Gap p.1.B s) (f : Gain p.1.B r)
    (k : 2*blockError d ε < s) (j : blockError d ε < r) :
    |sin (orbitAngle p)^2 - sin (orbitAngle q)^2| ≤ tolerance p s r d ε := by
  have c : Close p q (blockError d ε) := by simpa [blockError] using l.close a b
  have e := c.force_error hp.equations.1 hq.equations.1 hp.equations.2 hq.equations.2 g f k j
  obtain ⟨gp,C,t,m⟩ := (check_iff _).mp hp
  obtain ⟨gq,D,u,n⟩ := (check_iff _).mp hq
  have x := (m.recover gp).2
  have y := (n.recover gq).2
  rw [(m.clock_and_light gp).2.2.2.2.2.2.2,
    (n.clock_and_light gq).2.2.2.2.2.2.2,tolerance,x.strong_eq]
  exact (x.shadow_error y).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
      (mul_pos (by norm_num) C.b_pos).le)

theorem Check.margins (h : Check p) :
    (∃ s > 0, Gap p.1.B s) ∧ (∃ r > 0, Gain p.1.B r) :=
  ⟨h.1.2.margin,_,gain_inv h.1.1⟩

end
end Theory.EventGeometry.Orbital
