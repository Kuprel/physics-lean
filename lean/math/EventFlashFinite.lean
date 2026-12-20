import math.EventFlashClock

/-!
# A finite observation window

At any positive relative angular displacement d, the interval to the
next arrival gives a strict overestimate of the optical peak. The
overestimate is bounded by a constant times the inverse square of d.
-/
namespace Theory.EventGeometry.Spherical.Optics.Receiver
noncomputable section
open Real Set

variable {G : Exterior} (R : Receiver G) {u K d : ℝ}

theorem impact_pos (h : 0 < d) : 0 < R.impact d :=
  R.impact_zero ▸ R.increasing le_rfl h

theorem phase_bound (k : 1 ≤ K) (y : -R.Ω ≤ (K-1)*√(G.A G.p)) (h : 0 < d) :
    d ≤ K*R.bend (R.impact d) := by
  have w := R.valid h.le
  obtain ⟨p,m,z⟩ := R.comparison (zero_valid _) w (R.impact_pos h)
  simp only [R.straight,sub_zero,zero_mul] at p m z
  have l := mul_le_mul_of_nonneg_right y m.le
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have e := z.trans (mul_lt_mul_of_pos_right w.2 p)
  rw [limit,inv_mul_eq_div,lt_div_iff₀ b] at e
  have g := R.solves h.le
  rw [phase] at g
  linarith only [l,g,mul_le_mul_of_nonneg_left e.le (sub_nonneg.mpr k)]

theorem finite_impact (k : 1 ≤ K) (y : -R.Ω ≤ (K-1)*√(G.A G.p)) (h : 0 < d) :
    (1/R.impact d)^2 ≤ G.A G.p + (K*R.width/d)^2 := by
  have w := R.phase_bound k y h
  have b : 0 < K := one_pos.trans_le k
  have a := pos_of_mul_pos_right (h.trans_le w) b.le
  have z := R.finite (R.valid h.le) (R.impact_pos h)
  rw [← div_pow] at z
  have p := R.width_pos
  have m : R.width/R.bend (R.impact d) ≤ K*R.width/d := by
    rw [div_le_div_iff₀ a h]
    linarith only [mul_le_mul_of_nonneg_left w p.le]
  linarith only [z,pow_le_pow_left₀ (div_pos p a).le m 2]

theorem inverse_interval (h : 0 < d) :
    √(G.A G.p) < R.Ω+2*π/R.interval d ∧ R.Ω+2*π/R.interval d < 1/R.impact d := by
  have v := R.valid h.le
  have p := R.impact_pos h
  have t := R.interval_pos h.le
  obtain ⟨a,b⟩ := R.interval_bounds h.le
  have c := R.valid (show 0 ≤ d+2*π by positivity)
  rw [boundAt,div_mul_eq_mul_div,div_lt_iff₀ (R.denom v.1 v.2.le)] at a
  rw [boundAt,div_mul_eq_mul_div,lt_div_iff₀ (R.denom c.1 c.2.le)] at b
  have w := sqrt_pos.mpr (G.rising _ G.hp.le)
  constructor
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ t]
    have x := R.impact_pos (show 0 < d+2*π by positivity)
    have s := c.2
    rw [limit,← one_div,lt_div_iff₀ w] at s
    apply lt_of_mul_lt_mul_left _ x.le
    linarith only [b,mul_lt_mul_of_pos_right s t]
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ t]
    field_simp
    linarith only [a]

theorem finite_interval (k : 1 ≤ K) (y : -R.Ω ≤ (K-1)*√(G.A G.p)) (h : 0 < d) :
    G.A G.p < (R.Ω+2*π/R.interval d)^2 ∧
      (R.Ω+2*π/R.interval d)^2 < G.A G.p + (K*R.width/d)^2 := by
  obtain ⟨a,b⟩ := R.inverse_interval h
  have j := sqrt_nonneg (G.A G.p)
  have m := pow_lt_pow_left₀ a j (show 2 ≠ 0 by decide)
  rw [sq_sqrt (G.rising _ G.hp.le).le] at m
  exact ⟨m,(pow_lt_pow_left₀ b (j.trans a.le) (show 2 ≠ 0 by decide)).trans_le
    (R.finite_impact k y h)⟩

end
end Theory.EventGeometry.Spherical.Optics.Receiver
