import math.EventPhaseSparse
import math.EventRadialMass

/-!
# An upper bound for the total deficit

A radial null inequality bounds the weight by its value at the
receiving orbit. Integrating the remaining reciprocal square
controls the very first light interval, including at alignment.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G)

theorem angular_width : (∫ r in F.s..F.o, 1/r^2) = F.width := by
  have y (r : ℝ) (b : r ∈ uIcc F.s F.o) : 0 < r := by
    rw [uIcc_of_le F.span.le] at b
    exact (radial_pos F.inner).trans_le b.1
  have d (r : ℝ) (b : r ∈ uIcc F.s F.o) :
      HasDerivAt (fun x => -1/x) (1/r^2) r := by
    apply ((hasDerivAt_const r (-1:ℝ)).div (hasDerivAt_id' r) (y r b).ne').congr_deriv
    ring
  have c : ContinuousOn (fun r : ℝ => 1/r^2) (uIcc F.s F.o) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun _ b => pow_ne_zero _ (y _ b).ne')
  rw [integral_eq_sub_of_hasDerivAt d c.intervalIntegrable,Flash.width]
  ring

theorem budget_width (n : U.Dominant) :
    U.budget F ≤ (Optics.limit G*U.weight F.o)*F.width := by
  have c : ContinuousOn (fun r : ℝ => 1/r^2) (Icc F.s F.o) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun _ b =>
      pow_ne_zero _ (radial_pos (F.inner.trans_le b.1)).ne')
  rw [budget,action,← angular_width F,← integral_const_mul,← integral_const_mul]
  apply integral_mono_on F.span.le
    ((continuousOn_const.mul ((U.rate_cont _).mono (below_arc F.inner))).intervalIntegrable_of_Icc F.span.le)
    ((continuousOn_const.mul c).intervalIntegrable_of_Icc F.span.le)
  intro r k
  have p := F.inner.trans_le k.1
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have w : U.weight r ≤ U.weight F.o := by
    rw [weight,weight,← one_div,← one_div]
    exact one_div_le_one_div_of_le (U.root_pos (F.inner.trans F.span))
      (sqrt_le_sqrt (U.decreases n p (F.inner.trans F.span) k.2))
  have l := limit_pos G
  have z : 1 ≤ 1+speed G 1 (Optics.limit G) r := le_add_of_nonneg_right (sqrt_nonneg _)
  change √(G.A G.p)*U.actionRate (Optics.limit G) r ≤ (Optics.limit G*U.weight F.o)*(1/r^2)
  rw [actionRate]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_self (mul_nonneg (sq_nonneg _) (U.kernel_pos p).le) z) b.le)
  have e : √(G.A G.p)*Optics.limit G ^ 2 = Optics.limit G := by
    rw [Optics.limit]
    field_simp
  rw [← mul_assoc,e,kernel,← mul_div_assoc,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w l.le) (sq_nonneg _)

end
end Theory.EventGeometry.Spherical.Radial.Factor
