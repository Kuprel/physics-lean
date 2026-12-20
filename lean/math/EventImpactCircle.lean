import math.EventCriticalLimit

/-!
# A unit circle bound on the optical action

Rescale the impact by its critical value and call the result t.
The two numbers t and a = sqrt(1-t²) lie on the positive quarter
circle. The pointwise action dominates (1-a) times the limiting
action. The angular rate has a complementary upper bound.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics

def scaledImpact (G : Exterior) (u : ℝ) := √(G.A G.p)*u
def reserve (G : Exterior) (u : ℝ) := √(1-scaledImpact G u ^ 2)

variable {G : Exterior} {u r : ℝ}

theorem restore (G : Exterior) (u : ℝ) :
    scaledImpact G u * Optics.limit G = u := by
  have p := sqrt_pos.mpr (G.rising _ G.hp.le)
  rw [scaledImpact,Optics.limit]
  field_simp

theorem impact_range (v : Valid G u) :
    0 ≤ scaledImpact G u ∧ scaledImpact G u < 1 := by
  have p := sqrt_pos.mpr (G.rising _ G.hp.le)
  exact ⟨mul_nonneg p.le v.1,by rw [scaledImpact,mul_comm,← lt_div_iff₀ p,one_div]; exact v.2⟩

theorem circle (v : Valid G u) :
    scaledImpact G u ^ 2 + reserve G u ^ 2 = 1 := by
  obtain ⟨a,b⟩ := impact_range v
  have c := pow_lt_pow_left₀ b a (show 2 ≠ 0 by decide)
  rw [one_pow] at c
  rw [reserve,sq_sqrt (sub_pos.mpr c).le,add_sub_cancel]

theorem critical_speed (k : √G.h < r) :
    speed G 1 (Optics.limit G) r ^ 2 = 1 - potential G (Optics.limit G) r := by
  have h := (limiting G).edge
  have y := mul_le_mul_of_nonneg_left (G.optical_maximum (inside k).le).1
    (sq_nonneg (Optics.limit G))
  rw [speed,potential,sq_sqrt (sub_nonneg.mpr (y.trans_eq h)),one_pow]

theorem interpolate (v : Valid G u) (k : √G.h < r) :
    speed G 1 u r ^ 2 = reserve G u ^ 2 +
      scaledImpact G u ^ 2 * speed G 1 (Optics.limit G) r ^ 2 := by
  rw [v.clear.square k,one_pow,critical_speed k,potential,potential,
    mul_sub,mul_one,← mul_assoc (scaledImpact G u ^ 2),← mul_pow,restore]
  linarith only [circle v]

theorem speed_ceiling (v : Valid G u) (k : √G.h < r) :
    1+speed G 1 u r ≤ (1+reserve G u)*(1+speed G 1 (Optics.limit G) r) := by
  have a : 0 ≤ reserve G u := sqrt_nonneg _
  have b : 0 ≤ speed G 1 (Optics.limit G) r := sqrt_nonneg _
  have c : speed G 1 u r ≤ reserve G u + speed G 1 (Optics.limit G) r := by
    rw [← sq_le_sq₀ (v.clear.positive k).le (add_nonneg a b),interpolate v k]
    have y : scaledImpact G u ^ 2 ≤ 1 := by linarith [circle v,sq_nonneg (reserve G u)]
    linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg (speed G 1 (Optics.limit G) r)),
      mul_nonneg a b]
  linarith only [c,mul_nonneg a b]

theorem speed_floor (v : Valid G u) (k : √G.h < r) :
    reserve G u*scaledImpact G u*(1+speed G 1 (Optics.limit G) r) ≤ speed G 1 u r := by
  have a : 0 ≤ reserve G u := sqrt_nonneg _
  have b : 0 ≤ speed G 1 (Optics.limit G) r := sqrt_nonneg _
  have c := (impact_range v).1
  rw [← sq_le_sq₀ (by positivity) (v.clear.positive k).le,interpolate v k]
  let t := scaledImpact G u
  let w := speed G 1 (Optics.limit G) r
  let z := reserve G u
  have e : t^2+z^2 = 1 := circle v
  change (z*t*(1+w))^2 ≤ z^2 + t^2*w^2
  linarith only [sq_nonneg (z^2-t^2*w),congrArg (fun y => y*(z^2+t^2*w^2)) e]

end
end Theory.EventGeometry.Spherical.Radial.Factor
