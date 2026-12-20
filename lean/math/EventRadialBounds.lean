import math.EventRadialVacuum
import math.EventEchoTangent

/-!
# Two area bounds independent of the reciprocal condition

Under dominant energy one usable untimed table gives an upper
bound. A co-rotating arrival stream gives another. Equality of
the first with the *actual* area characterizes vacuum up to the
observer. Two equal estimates do not certify that equality.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Filter Topology Orbital Optics JacobiEvolution.Coupled

namespace Factor
variable {G : Exterior} (U : Factor G) {r : ℝ}

def localBound (r : ℝ) := areaLimit (U.D r * G.A (r^2)) (U.D r * G.Q (r^2))

theorem gap_identity (p : √G.h < r) :
    (U.localBound r - U.mass r ^ 2) * (27*(U.D r * G.A (r^2))) =
      U.pressure r ^ 2 * (4*(1-U.D r * G.F (r^2))+r^2*(U.D r*G.A (r^2))) := by
  have a := U.pos _ p
  have b := G.rising _ (inside p).le
  rw [localBound,areaLimit,sub_mul,div_mul_cancel₀ _ (by positivity),mass,pressure,Exterior.Q]
  ring

theorem local_bound (n : U.Dominant) (p : √G.h < r) :
    U.mass r ^ 2 ≤ U.localBound r := by
  have j := U.pos _ p
  have k := G.rising _ (inside p).le
  have a := sub_pos.mpr (U.inverse_lt n p)
  have v := (U.gap_identity p).symm ▸
    (show 0 ≤ U.pressure r ^ 2 * (4*(1-U.D r * G.F (r^2))+r^2*(U.D r*G.A (r^2))) by positivity)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left v (by positivity))

theorem area_upper (n : U.Dominant) (p : √G.h < r) : G.h ≤ U.localBound r := by
  have b := pow_le_pow_left₀ (sqrt_nonneg G.h) (U.bound n p) 2
  rw [sq_sqrt G.hh.le] at b
  exact b.trans (U.local_bound n p)

theorem saturation (n : U.Dominant) (p : √G.h < r) :
    G.h = U.localBound r ↔ U.EmptyTo r := by
  have a := U.bound n p
  constructor
  · intro e
    apply (U.equality n p).mp
    apply le_antisymm _ a
    rw [le_sqrt ((sqrt_nonneg G.h).trans a) G.hh.le]
    exact (U.local_bound n p).trans_eq e.symm
  · intro e
    have j := U.pos _ p
    have k := G.rising _ (inside p).le
    have v := U.gap_identity p
    rw [(U.equality n p).mpr e,sq_sqrt G.hh.le,
      (U.no_stress n p (e _ ⟨p,le_rfl⟩)).1,zero_pow (by decide : 2 ≠ 0),zero_mul] at v
    exact (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (by positivity))).symm

theorem table (n : U.Dominant) (F : Flash G) {p : Snapshot} {t : ℝ}
    (a : Seen p (U.site F (U.allows n F)) t) (k : Full.Good p) :
    G.area ≤ Spherical.estimate p ∧ (G.area = Spherical.estimate p ↔ U.EmptyTo F.o) := by
  obtain ⟨m,_,w⟩ := a.line k
  rw [U.scaled,Flash.orbit,G.site_q] at w
  rw [Spherical.estimate,m,w,Exterior.area]
  have v := F.inner.trans F.span
  have z : 0 < 4*π := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (U.area_upper n v) z.le,
    (mul_right_inj' z.ne').trans (U.saturation n v)⟩

theorem peak_bound (n : U.Dominant) (p : √G.p ≤ r) :
    G.h * (U.D r * G.A G.p) ≤ 4/27 := by
  have q := Optics.peak G
  have e := U.area_upper n q
  have b := G.rising _ G.hp.le
  have d := U.pos _ q
  rw [localBound,areaLimit,sq_sqrt G.p_pos.le,Exterior.Q,G.photon,sub_self,mul_zero,sub_zero,
    one_pow,mul_one,le_div_iff₀ (by positivity)] at e
  have k := U.decreases n q (q.trans_le p) p
  linarith only [e,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k b.le) G.hh.le]

end Factor

namespace Echo.Observed
variable {G : Exterior} {U : Factor G} {F : Flash G} {L : Tables} (h : Observed L U F)
include h

theorem bounds (n : U.Dominant) :
    G.h ≤ areaLimit (read L slope) (read L intercept) ∧ G.h * weight L ≤ 4/27 ∧
      (G.h = areaLimit (read L slope) (read L intercept) ↔ U.EmptyTo F.o) := by
  obtain ⟨_,a,q,_⟩ := h.local_data
  have v := F.inner.trans F.span
  rw [a,q,h.scale]
  exact ⟨U.area_upper n v,U.peak_bound n F.outer.le,U.saturation n v⟩

end Echo.Observed
end
end Theory.EventGeometry.Spherical.Radial
