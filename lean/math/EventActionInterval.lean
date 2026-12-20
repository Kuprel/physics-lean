import math.EventActionBounds

/-!
# An interval for the entire missing phase from one finite ray

Write B for the angular advance, T for the extra travel time in
units of the photon circle and S for the limiting total deficit.
Then B - T ≤ S and T² + 2 T S ≤ B². The second bound uses the
quarter-circle constraint on impact and a square completion.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics

variable {G : Exterior} (U : Factor G) (F : Flash G) {u v : ℝ}

def extra (u : ℝ) := √(G.A G.p)*(U.duration F u-U.duration F 0)

theorem budget_nonneg : 0 ≤ U.budget F := by
  have c := U.bend_bound F (zero_valid G)
  rwa [U.straight,mul_zero] at c

theorem extra_nonneg (k : Valid G u) : 0 ≤ U.extra F u := by
  rw [extra]
  apply mul_nonneg (sqrt_nonneg _)
  rcases k.1.eq_or_lt with e|e
  · rw [← e,sub_self]
  have m := (U.comparison F (zero_valid _) k e).2.1
  rw [zero_mul] at m
  exact m.le

theorem budget_lower (k : Valid G u) :
    U.bend F u - U.extra F u ≤ U.budget F := by
  have b := mul_le_mul_of_nonneg_left (U.intercept_bounds F k).2 (sqrt_nonneg (G.A G.p))
  rwa [interceptAt,mul_sub,← mul_assoc,Optics.limit,
    mul_inv_cancel₀ (sqrt_pos.mpr (G.rising _ G.hp.le)).ne',one_mul] at b

private theorem disc {a t B S T : ℝ} (h : t^2+a^2 = 1)
    (m : 0 ≤ T) (n : 0 ≤ S) (p : T+S ≤ t*B+a*S) :
    T^2+2*T*S ≤ B^2 := by
  have q := pow_le_pow_left₀ (add_nonneg m n) p 2
  linarith only [q,sq_nonneg (a*B-t*S),congrArg (fun x => x*(B^2+S^2)) h]

theorem budget_upper (k : Valid G u) :
    U.extra F u ^ 2 + 2*U.extra F u * U.budget F ≤ U.bend F u ^ 2 := by
  apply disc (circle k) (U.extra_nonneg F k) (U.budget_nonneg F)
  have y := mul_le_mul_of_nonneg_left (U.lower_action F k) (sqrt_nonneg (G.A G.p))
  rw [U.action_eq F k] at y
  unfold extra budget scaledImpact
  linarith only [y]

theorem joint (k : Valid G u) (l : Valid G v) :
    U.extra F u ^ 2 + 2*U.extra F u * (U.bend F v - U.extra F v) ≤ U.bend F u ^ 2 := by
  have m := U.extra_nonneg F k
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (U.budget_lower F l)
    (by positivity : 0 ≤ 2*U.extra F u)) _).trans (U.budget_upper F k)

end
end Theory.EventGeometry.Spherical.Radial.Factor
