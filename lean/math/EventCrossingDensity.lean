import math.EventTiltSource
import math.EventFinitePressure

/-!
# The density from two normal channels, or one added to a survey

Compare a rest launch to one with orthonormal radial and tangential
velocity components √2 and 1. The density follows from the difference
after a specified boost correction. If metric and pressure outputs
are known instead, even a purely radial launch suffices.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Optics Spherical.Radial
open AxisSurvey.Span

def still : V := ![1,0,0,0]
def oblique : V := ![2,√2,0,1]
def passing : V := ![√2,1,0,0]

theorem unit :
    eta still still = -1 ∧ eta oblique oblique = -1 ∧ eta passing passing = -1 ∧
    0 < still 0 ∧ 0 < oblique 0 ∧ 0 < passing 0 ∧
    eta Tilt.n still = 0 ∧ eta Tilt.n oblique = 0 ∧ eta Tilt.n passing = 0 := by
  simp [eta,still,oblique,passing,Tilt.n]
  norm_num

theorem laws (B : Radial.Frame) :
    B.tide Tilt.n still = B.S.a ∧
    B.tide Tilt.n oblique = 4*B.S.a + (Tilt.sphere B - 2*Tilt.mixed B) ∧
    B.tide Tilt.n passing = 2*B.S.a - Tilt.mixed B := by
  simp [Frame.tide_eq,Site.wedges,Frame.extra,Tilt.sphere,Tilt.mixed,Tilt.n,
    still,oblique,passing]
  all_goals norm_num
  all_goals constructor <;> ring

variable {G : Exterior} {U : Factor G} {F : Flash G} {h : U.small F} {p q : Batch}

theorem two (b : Shows p ((U.frame F h).tide Tilt.n still))
    (v : Shows q ((U.frame F h).tide Tilt.n oblique)) :
    tide q - 4*tide p = U.density F.o / F.o^2 := by
  obtain ⟨i,j,_⟩ := laws (U.frame F h)
  rw [b.value,v.value,i,j,add_sub_cancel_left,(Tilt.stress U F h).1]

theorem null (b : Shows p ((U.frame F h).tide Tilt.n still))
    (v : Shows q ((U.frame F h).tide Tilt.n passing)) :
    2*(tide q - tide p) = (U.density F.o + U.pressure F.o) / F.o^2 := by
  obtain ⟨i,_,j⟩ := laws (U.frame F h)
  obtain ⟨d,m,_⟩ := Tilt.stress U F h
  rw [b.value,v.value,i,j,add_div,← d,← m]
  ring

theorem energy (b : Shows p ((U.frame F h).tide Tilt.n still))
    (v : Shows q ((U.frame F h).tide Tilt.n passing)) :
    tide p ≤ tide q ↔ 0 ≤ U.density F.o + U.pressure F.o := by
  rw [← sub_nonneg,← mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 2),null b v]
  rw [le_div_iff₀ (sq_pos_of_pos (radial_pos (F.inner.trans F.span))),zero_mul]

def densityOf (z : Result) (k : ℝ) :=
  2*z.1.1^2*k + z.2 - 1 - 2*pressureOf z

theorem density_cont (U : Factor G) (F : Flash G) (k : ℝ) :
    ContinuousAt (fun z : Result × ℝ => densityOf z.1 z.2) (conclusion U F,k) := by
  have a : ContinuousAt (fun z : Result × ℝ => pressureOf z.1) (conclusion U F,k) :=
    (pressure_cont U F).comp (f:=Prod.fst) (x:=(conclusion U F,k)) continuousAt_fst
  exact ((((continuousAt_const.mul (continuousAt_fst.fst.fst.pow 2)).mul
    continuousAt_snd).add continuousAt_fst.snd).sub continuousAt_const).sub
    (continuousAt_const.mul a)

theorem one (v : Shows q ((U.frame F h).tide Tilt.n passing)) :
    densityOf (conclusion U F) (tide q) = U.density F.o := by
  obtain ⟨_,_,j⟩ := laws (U.frame F h)
  let B := U.frame F h
  have r := radial_pos (F.inner.trans F.span)
  have k : F.o^2 * Tilt.sphere B = 1 - (conclusion U F).2 := by
    change F.o^2 * ((1-(U.site F h).f)*(U.site F h).r⁻¹^2) =
      1 - U.D F.o*G.F F.x
    rw [U.radius]
    change F.o^2*((1-U.D F.o*G.F F.x)*F.o⁻¹^2) = _
    field_simp
  obtain ⟨d,m,_⟩ := Tilt.stress U F h
  rw [eq_div_iff (pow_ne_zero 2 r.ne')] at d m
  rw [densityOf,pressure,v.value,j,show (conclusion U F).1.1 = F.o from rfl,← d,← m]
  unfold B at k
  linarith only [k]

end
end Theory.EventGeometry.Crossing
