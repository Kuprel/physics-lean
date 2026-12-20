import math.EventRadialBounds
import math.EventFlashFinite

/-!
# A bound at finite winding with no emitter radius or calibration of static time

A decreasing radial factor makes the optical weight largest at the
receiver. This cancels the unknown factor from the error term when
the measurements are expressed in the laboratory's units.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (n : U.Dominant) (F : Flash G)
include n

theorem at_most {u : ℝ} (k : Valid G u) :
    U.bend F u ≤ U.weight F.o * angle G F.s F.o u := by
  have a := k.clear.turn.mono (below_arc (o:=F.o) F.inner)
  have b := (U.turn_cont k.clear).mono (below_arc (o:=F.o) F.inner)
  unfold angle bend
  rw [← integral_const_mul]
  apply integral_mono_on F.span.le (b.intervalIntegrable_of_Icc F.span.le)
    ((continuousOn_const.mul a).intervalIntegrable_of_Icc F.span.le)
  intro r p
  have v := F.inner.trans_le p.1
  have c : 0 ≤ turnRate G u r :=
    div_nonneg (div_nonneg k.1 (sq_nonneg _)) (k.clear.positive v).le
  apply mul_le_mul_of_nonneg_right _ c
  rw [weight,weight,← one_div,← one_div]
  exact one_div_le_one_div_of_le (U.root_pos (F.inner.trans F.span))
    (sqrt_le_sqrt (U.decreases n v (F.inner.trans F.span) p.2))

theorem width_error (C : Receiver G) (w : C.bend = U.bend F) {K d : ℝ}
    (k : 1 ≤ K) (r : -C.Ω ≤ (K-1)*√(G.A G.p)) (h : 0 < d) :
    U.D F.o * ((C.Ω+2*π/C.interval d)^2-G.A G.p) < (K*F.width)^2/d^2 := by
  let u := C.impact d
  have t := C.valid h.le
  have v := C.impact_pos h
  have m := U.at_receiver F
  have b := U.root_pos (F.inner.trans F.span)
  have a : 0 < K := one_pos.trans_le k
  have z : d ≤ K * (U.weight F.o * angle G F.s F.o u) := by
    have j := C.phase_bound k r h
    rw [w] at j
    exact j.trans (mul_le_mul_of_nonneg_left (U.at_most n F t) a.le)
  have y : U.root F.o * d ≤ K * angle G F.s F.o u := by
    rw [weight,mul_left_comm K,inv_mul_eq_div,le_div_iff₀ b,mul_comm] at z
    exact z
  have p := pow_le_pow_left₀ (mul_pos b h).le y 2
  rw [mul_pow,U.root_sq (F.inner.trans F.span),mul_pow] at p
  have g : F.width^2 / angle G F.s F.o u ^ 2 ≤ (K*F.width)^2/d^2/U.D F.o := by
    have q : 0 < angle G F.s F.o u := pos_of_mul_pos_right ((mul_pos b h).trans_le y) a.le
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg F.width)]
  have j := pow_lt_pow_left₀ (C.inverse_interval h).2
    ((sqrt_nonneg _).trans (C.inverse_interval h).1.le) (show 2 ≠ 0 by decide)
  rw [← lt_div_iff₀' m]
  exact (sub_lt_sub_right j _).trans_le ((F.finite t v).trans g)

theorem weighted_interval {d : ℝ} (h : 0 < d) :
    U.D F.o * ((F.ω+2*π/(U.co F).interval d)^2-G.A G.p) < F.width^2/d^2 := by
  have a := U.width_error n F (U.co F) rfl (K:=1) le_rfl (by
    change -F.ω ≤ _
    rw [sub_self,zero_mul]
    exact neg_nonpos.mpr F.omega_pos.le) h
  rw [one_mul] at a
  exact a

theorem finite_bound {d : ℝ} (h : 0 < d) :
    G.h * (U.D F.o * (F.ω+2*π/(U.co F).interval d)^2) < 4/27 + 1/d^2 := by
  have a := mul_lt_mul_of_pos_left (U.weighted_interval n F h) G.hh
  have k := div_lt_div_of_pos_right F.width_sq (sq_pos_of_pos h)
  rw [div_div,one_div] at k
  have b := mul_lt_mul_of_pos_left k G.hh
  have e : G.h * (G.h*d^2)⁻¹ = 1/d^2 := by have := G.hh; field_simp
  rw [e] at b
  linarith only [a,b,U.peak_bound n F.outer.le]

end
end Theory.EventGeometry.Spherical.Radial.Factor
