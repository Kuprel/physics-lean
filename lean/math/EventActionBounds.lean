import math.EventImpactCircle

/-!
# Inequalities for a finite ray passing the photon sphere

Let S denote the limiting total angular deficit. The same S bounds
the angular advance of each finite ray and gives a lower bound on
its action. No energy assumption or bound on the matter is used.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G) {u r : ℝ}

def budget := √(G.A G.p)*U.action F (Optics.limit G)

theorem kernel_lower (v : Valid G u) (k : √G.h < r) :
    (1-reserve G u)*U.actionRate (Optics.limit G) r ≤ U.actionRate u r := by
  have x : 0 ≤ speed G 1 (Optics.limit G) r := sqrt_nonneg _
  have z := v.clear.positive k
  have j := U.kernel_pos k
  have e : (1-reserve G u) * (1+reserve G u) = scaledImpact G u ^ 2 := by
    linarith only [circle v]
  have a : 0 ≤ 1-reserve G u := sub_nonneg.mpr (by
    rw [← sq_le_sq₀ (show 0 ≤ reserve G u from sqrt_nonneg _) one_pos.le]
    linarith [circle v,sq_nonneg (scaledImpact G u)])
  have c := mul_le_mul_of_nonneg_left (speed_ceiling v k) a
  rw [← mul_assoc,e] at c
  have y := mul_le_mul_of_nonneg_left c (mul_nonneg (sq_nonneg (Optics.limit G)) j.le)
  have b : scaledImpact G u ^ 2 * Optics.limit G ^ 2 = u^2 := by rw [← mul_pow,restore]
  rw [actionRate,actionRate,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [y,congrArg (fun s => s*U.kernel r*(1+speed G 1 (Optics.limit G) r)) b]

theorem lower_action (v : Valid G u) :
    (1-reserve G u)*U.action F (Optics.limit G) ≤ U.action F u := by
  rw [action,action,← integral_const_mul]
  apply integral_mono_on F.span.le
    ((continuousOn_const.mul ((U.rate_cont _).mono (below_arc F.inner))).intervalIntegrable_of_Icc F.span.le)
    (((U.rate_cont _).mono (below_arc F.inner)).intervalIntegrable_of_Icc F.span.le)
  exact fun _ b => U.kernel_lower v (F.inner.trans_le b.1)

theorem turn_upper (v : Valid G u) (k : √G.h < r) :
    reserve G u*U.turn u r ≤ √(G.A G.p)*U.actionRate (Optics.limit G) r := by
  have x : 0 ≤ speed G 1 (Optics.limit G) r := sqrt_nonneg _
  have z := v.clear.positive k
  have j := U.kernel_pos k
  have l := limit_pos G
  have c := mul_le_mul_of_nonneg_left (speed_floor v k)
    (mul_nonneg l.le j.le)
  have y : u = scaledImpact G u*Optics.limit G := (restore G u).symm
  have w : √(G.A G.p)*Optics.limit G = 1 :=
    mul_inv_cancel₀ (sqrt_pos.mpr (G.rising _ G.hp.le)).ne'
  have b : U.turn u r = u*U.kernel r/speed G 1 u r := by
    unfold turn turnRate kernel
    ring
  rw [b,actionRate,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [c,congrArg (fun s => reserve G u*s*U.kernel r*(1+speed G 1 (Optics.limit G) r)) y,
    congrArg (fun s => s*Optics.limit G*U.kernel r*speed G 1 u r) w]

theorem bend_bound (v : Valid G u) : reserve G u*U.bend F u ≤ U.budget F := by
  rw [bend,budget,action,← integral_const_mul,← integral_const_mul]
  apply integral_mono_on F.span.le
    ((continuousOn_const.mul ((U.turn_cont v.clear).mono (below_arc F.inner))).intervalIntegrable_of_Icc F.span.le)
    ((continuousOn_const.mul ((U.rate_cont _).mono (below_arc F.inner))).intervalIntegrable_of_Icc F.span.le)
  exact fun _ b => U.turn_upper v (F.inner.trans_le b.1)

end
end Theory.EventGeometry.Spherical.Radial.Factor
