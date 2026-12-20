import math.EventSpanPacket

/-!
# Radial information from secants

The derivative of the accumulated deficit is a ratio M/J.
Here J is increasing for all admissible profiles and involves
only radius and normalized lapse. The radial null inequality
makes M nondecreasing. Secants on either side then bracket M.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

variable {G : Exterior} {U : Factor G}

def mono (U : Factor G) := AntitoneOn U.D (Ioi (√G.p))

def multiplier (U : Factor G) (r : ℝ) := Optics.limit G*U.weight r
def size (G : Exterior) (r : ℝ) := r^2*(1+speed G 1 (Optics.limit G) r)

theorem energy (h : ∀ r > √G.p, 0 ≤ U.density r+U.pressure r) : mono U := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ w => (U.deriv _ ((Optics.peak G).trans w)).continuousAt.continuousWithinAt
  · exact fun _ w => (U.deriv _ ((Optics.peak G).trans (interior_subset w))).differentiableAt.differentiableWithinAt
  intro t a
  have z : √G.p < t := interior_subset a
  have y := (Optics.peak G).trans z
  rw [(U.deriv t y).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((U.radial_null y).mp (h t z))

theorem of_dominant (h : U.Dominant) : mono U :=
  (U.decreases h).mono (Ioi_subset_Ioi (Optics.peak G).le)

variable {x y : ℝ}

theorem increasing (d : mono U) : MonotoneOn (multiplier U) (Ioi (√G.p)) := by
  intro x a y b c
  rw [multiplier,multiplier,Factor.weight,Factor.weight,← one_div,← one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (U.root_pos ((Optics.peak G).trans b))
    (sqrt_le_sqrt (d a b c))) (limit_pos G).le

theorem positive (U : Factor G) (h : √G.p < x) : 0 < multiplier U x :=
  mul_pos (limit_pos G) (U.weight_pos ((Optics.peak G).trans h))

theorem size_pos (G : Exterior) (h : √G.p < x) : 0 < size G x :=
  mul_pos (sq_pos_of_pos (radial_pos ((Optics.peak G).trans h)))
    (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))

private theorem ratio (h : √G.p < x) (w : x ≤ y) :
    G.F (y^2)/y^2 ≤ G.F (x^2)/x^2 := by
  have c := radial_pos ((Optics.peak G).trans h)
  have a := pow_lt_pow_left₀ h (sqrt_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_sqrt G.p_pos.le] at a
  have b := pow_le_pow_left₀ c.le w 2
  have k := G.support (G.hp.trans a).le ((G.hp.trans a).le.trans b)
  rw [div_le_div_iff₀ (sq_pos_of_pos (c.trans_le w)) (sq_pos_of_pos c)]
  have e := mul_nonneg (G.intercept_pos a).le (sub_nonneg.mpr b)
  unfold Exterior.line Exterior.Q at *
  linarith only [e,mul_le_mul_of_nonneg_right k (sq_nonneg x)]

theorem grows (G : Exterior) : MonotoneOn (size G) (Ioi (√G.p)) := by
  intro x a y b c
  have w := radial_pos ((Optics.peak G).trans a)
  exact mul_le_mul (pow_le_pow_left₀ w.le c 2)
    (add_le_add_right (sqrt_le_sqrt (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (ratio a c) (sq_nonneg (Optics.limit G))) ((1:ℝ)^2))) _)
    (add_nonneg zero_le_one (sqrt_nonneg _)) (sq_nonneg _)

theorem slope (U : Factor G) (h : √G.p < x) :
    √(G.A G.p)*U.actionRate (Optics.limit G) x = multiplier U x / size G x := by
  have o := radial_pos ((Optics.peak G).trans h)
  have z := sqrt_pos.mpr (G.rising _ G.hp.le)
  have t : 0 < 1+speed G 1 (Optics.limit G) x :=
    add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)
  rw [multiplier,size,Factor.actionRate,Factor.kernel,Optics.limit]
  field_simp

theorem derivative (U : Factor G) {s : ℝ} (k : √G.h < s) (h : √G.p < x) :
    HasDerivAt (U.accumulation s) (multiplier U x / size G x) x := by
  rw [← slope U h]
  exact U.accumulates k ((Optics.peak G).trans h)

theorem radial_value (U : Factor G) (F : Flash G) :
    (G.F F.x/G.A G.p)/(multiplier U F.o)^2 = U.D F.o*G.F F.x := by
  rw [multiplier,Optics.limit,Factor.weight,mul_pow,inv_pow,inv_pow,
    sq_sqrt (G.rising _ G.hp.le).le,U.root_sq (F.inner.trans F.span)]
  have x := G.rising _ G.hp.le
  have k := U.at_receiver F
  field_simp

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
