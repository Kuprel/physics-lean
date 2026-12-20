import math.EventFlashTest

/-!
# What even a complete sequence of arrivals cannot detect

If the exterior is unchanged down to the emission radius, the
outgoing rays have the same time and angle integrals. This
preserves all the finite arrivals as well as their limiting gaps.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

variable {G H : Exterior}

structure Same (F : Flash G) (B : Flash H) : Prop where
  source : B.s = F.s
  receiver : B.o = F.o
  site : B.orbit = F.orbit
  threshold : H.Pass B.x B.orbit.rider = G.Pass F.x F.orbit.rider
  long : B.longer = F.longer
  short : B.shorter = F.shorter
  shadow : B.shadow = F.shadow
  positive : B.co.arrival = F.co.arrival
  negative : B.counter.arrival = F.counter.arrival
  forward : B.withMotion = F.withMotion
  backward : B.against = F.against

namespace Same
variable {F : Flash G} {B : Flash H} (k : Same F B)
include k

theorem accepts {p : Snapshot} : B.accepts p ↔ F.accepts p := by
  rw [Flash.accepts,Flash.accepts,k.site]

theorem history (Q : Mat) (t : ℝ) :
    Full.sample (B.orbit.experiment Q) t = Full.sample (F.orbit.experiment Q) t := by
  rw [k.site]

end Same

theorem same_arrivals (R : Receiver G) (U : Receiver H) (l : limit H = limit G)
    (a : U.bend = R.bend) (t : U.duration = R.duration)
    (w : U.Ω = R.Ω) : U.arrival = R.arrival := by
  have e : U.phase = R.phase := by
    funext u
    rw [Receiver.phase,Receiver.phase,a,t,w]
  funext d
  rw [Receiver.arrival,Receiver.arrival,t,Receiver.impact,Receiver.impact,e,l]

theorem Flash.transfer (F : Flash G) (e : Shared G H) (p : H.h < F.s^2)
    (g : EqOn H.F G.F (Ici (F.s^2))) : ∃ B : Flash H, Same F B := by
  have m := radial_pos F.inner
  have r : √H.h < F.s := (sqrt_lt_sqrt H.hh.le p).trans_eq (sqrt_sq m.le)
  let B : Flash H := ⟨F.s,F.o,r,by rw [e.photon];exact F.below,by rw [e.photon];exact F.outer⟩
  have b : H.A H.p = G.A G.p := by rw [e.photon,(e.data _ le_rfl).2.1]
  have l : limit H = limit G := by rw [limit,limit,b]
  have z : B.orbit = F.orbit := e.site F.above B.above
  have w : B.ω = F.ω := congrArg Site.spin z
  have c : B.clock = F.clock := by
    rw [Flash.clock,Flash.clock,← H.site_q B.above,← G.site_q F.above]
    exact congrArg (fun S : Site => √S.q) z
  have j : B.shadow = F.shadow := by
    rw [Flash.shadow,Flash.shadow,show B.x = F.x from rfl,b,Exterior.Q,Exterior.Q,
      (e.data _ F.above.le).1,(e.data _ F.above.le).2.1]
  have u {x : ℝ} (h : x ∈ uIcc F.s F.o) : H.F (x^2) = G.F (x^2) := by
    rw [uIcc_of_le F.span.le] at h
    exact g (pow_le_pow_left₀ m.le h.1 2)
  have a : angle H B.s B.o = angle G F.s F.o := by
    funext v
    apply intervalIntegral.integral_congr
    intro x h
    rw [turnRate,turnRate,speed,speed,potential,potential,u h]
  have t : travel H B.s B.o = travel G F.s F.o := by
    funext v
    apply intervalIntegral.integral_congr
    intro x h
    rw [delayRate,delayRate,speed,speed,potential,potential,u h]
  have y := same_arrivals F.co B.co l a t w
  have d := same_arrivals F.counter B.counter l a t (congrArg Neg.neg w)
  refine ⟨B,rfl,rfl,z,?_,?_,?_,j,y,d,?_,?_⟩
  · rw [z]
    exact e.sky F.above _
  · rw [Flash.longer,Flash.longer,c,w,b]
  · rw [Flash.shorter,Flash.shorter,c,w,b]
  · funext δ n
    rw [Flash.withMotion,Flash.withMotion,c,Receiver.gap,Receiver.gap,y]
  · funext δ n
    rw [Flash.against,Flash.against,c,Receiver.gap,Receiver.gap,d]

end
end Theory.EventGeometry.Spherical.Optics
