import math.EventCrossingMotion
import math.EventCrossingSignal

/-!
# Stress and speed without supplying the velocity

Only the two rest directions and the geometry of the moving
laboratory's axes are specified. All nondegeneracy tests in
the decoder can be stated on the data themselves.
-/
namespace Theory.EventGeometry.Crossing.Motion
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Optics Spherical.Radial

namespace Data
variable (d : Data)

def usable := d.M ≠ 0 ∧ d.boost ≠ 1
def density := d.sphere - 2*d.mixed
def pressure := 2*d.a - d.sphere
def transverse := d.b + d.a + d.mixed

variable {d} {G : Exterior} {U : Factor G} {F : Flash G} {h : U.small F}
  {p : Path} (r : d.Fits (U.frame F h) p)
include r

theorem Fits.criterion (n : U.Dominant) : d.usable ↔ p.tilted := by
  have e : U.E F.o ≤ 0 := by
    have m := (abs_le.mp (n F.o (F.inner.trans F.span)).2.1).1
    exact (U.radial_null (F.inner.trans F.span)).mp (by linarith only [m])
  have t := (different (U.frame F h) e).ne'
  constructor
  · rintro ⟨v,w⟩
    obtain ⟨a,b,_⟩ := r.check.mp v
    exact ⟨(r.moving v).mp w,a,b⟩
  rintro ⟨v,a,b⟩
  have m := r.check.mpr ⟨a,b,t⟩
  exact ⟨m,(r.moving m).mpr v⟩

theorem Fits.recovery (k : d.usable) :
    d.speed = (p.w/p.g)^2 ∧ d.C = p.c^2 ∧ d.S = p.s^2 ∧
    d.density = U.density F.o/F.o^2 ∧ d.pressure = U.pressure F.o/F.o^2 ∧
      d.transverse = U.transverse F.o/F.o^2 := by
  obtain ⟨a,b⟩ := k
  refine ⟨r.velocity a,(r.angle a).1,(r.angle a).2,?_⟩
  rw [density,pressure,transverse,r.radial a b,r.angular a b,r.values.1,r.values.2.1]
  exact Tilt.stress U F h

omit r in
theorem Fits.halo {h : Halo.factor.small Halo.pulse}
    (r : d.Fits (Halo.factor.frame Halo.pulse h) p) (k : d.usable) :
    d.density = 81/512000 ∧ d.pressure = -77/512000 ∧
      d.transverse = 193/1536000 := by
  obtain ⟨_,_,_,a,b,c⟩ := r.recovery k
  rw [a,b,c]
  norm_num [Halo.pulse,Halo.factor,Halo.model,Halo.f,Halo.a,Halo.d,Halo.e,Halo.j,
    Factor.density,Factor.pressure,Factor.transverse]

end Data

theorem possible :
    ∃ (p : Path) (d : Data) (h : Halo.factor.small Halo.pulse),
      d.Fits (Halo.factor.frame Halo.pulse h) p ∧ d.usable ∧
      d.speed = 9/25 ∧ d.C = 9/25 ∧ d.S = 16/25 ∧ d.density = 81/512000 := by
  let p : Path := ⟨5/4,3/4,3/5,4/5,by norm_num,by norm_num,by norm_num⟩
  let h := Halo.factor.allows Halo.dominant Halo.pulse
  obtain ⟨d,r⟩ := Data.supply (Halo.factor.frame Halo.pulse h) p
  have k := (r.criterion Halo.dominant).mpr (by norm_num [Path.tilted,p])
  obtain ⟨s,a,b,_⟩ := r.recovery k
  refine ⟨p,d,h,r,k,?_,?_,?_,(r.halo k).1⟩ <;> norm_num [s,a,b,p]

end
end Theory.EventGeometry.Crossing.Motion
