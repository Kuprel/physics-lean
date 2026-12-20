import math.EventTiltFrame
import math.EventLaunchBranch

/-!
# Local Einstein tensor from four unordered sets of probability pairs

A single specified boost suffices in the static spherical class.
The decoder is independent of the areal radius, lapse and radial factor.
Its inputs are the laboratory settings and probability records.
-/
namespace Theory.EventGeometry.Crossing.Tilt
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Radial Spherical.Optics

structure Report where
  X : Batch
  Z : Batch
  Y : Batch
  N : Batch

namespace Report
variable (p : Report)

def Matches (B : Frame) : Prop :=
  Shows p.X (B.tide x u) ∧ Shows p.Z (B.tide z u) ∧
    Shows p.Y (B.tide y u) ∧ Shows p.N (B.tide n u)

def a := (25*tide p.Y - tide p.X)/24
def b := p.a + (tide p.X - tide p.Z)/3
def c := (4*p.b + p.a - tide p.X)/4
def t := (tide p.N - 9*p.a + 4*p.c)/4

def density := p.t - 2*p.c
def pressure := 2*p.a - p.t
def transverse := p.b + p.a + p.c

variable {p} {B : Frame}

theorem supply (B : Frame) : ∃ p : Report, p.Matches B := by
  obtain ⟨r,h⟩ := realizable (B.tide x u)
  obtain ⟨s,g⟩ := realizable (B.tide z u)
  obtain ⟨v,k⟩ := realizable (B.tide y u)
  obtain ⟨w,l⟩ := realizable (B.tide n u)
  exact ⟨⟨r,s,v,w⟩,h,g,k,l⟩

theorem Matches.planes (h : p.Matches B) :
    p.a = B.S.a ∧ p.b = radial B ∧ p.c = mixed B ∧ p.t = sphere B := by
  obtain ⟨j,k,l,m⟩ := channels B
  obtain ⟨r,s,v,w⟩ := h
  simp only [a,b,c,t,r.value,s.value,v.value,w.value,j,k,l,m]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem Matches.all (h : p.Matches B) (v w : V) :
    B.tide v w =
      p.b*(v 0*w 1-v 1*w 0)^2 +
      p.a*((v 0*w 2-v 2*w 0)^2+(v 0*w 3-v 3*w 0)^2) -
      p.c*((v 1*w 2-v 2*w 1)^2+(v 1*w 3-v 3*w 1)^2) +
      p.t*(v 2*w 3-v 3*w 2)^2 := by
  obtain ⟨a',b',c',t'⟩ := h.planes
  rw [a',b',c',t',Frame.tide_eq,Site.wedges,Frame.extra,radial,mixed,sphere]
  ring

theorem Matches.source {G : Exterior} {U : Factor G} {F : Flash G} {v : U.small F}
    (h : p.Matches (U.frame F v)) :
    p.density = U.density F.o / F.o^2 ∧ p.pressure = U.pressure F.o / F.o^2 ∧
      p.transverse = U.transverse F.o / F.o^2 := by
  obtain ⟨a',b',c',t'⟩ := h.planes
  rw [density,pressure,transverse,a',b',c',t']
  exact stress U F v

end Report

end
end Theory.EventGeometry.Crossing.Tilt
