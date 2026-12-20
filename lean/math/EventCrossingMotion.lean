import math.EventCrossingLaw

/-!
# Infer the boost and the tilt from the tidal readings

Use two reference axes at rest and four settings in the moving
laboratory. The formulas require a nonzero mixed entry. This
and a nontrivial boost can be checked on the measured data.
-/
namespace Theory.EventGeometry.Crossing.Motion
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Optics Spherical.Radial

structure Data where
  normal : Batch
  radial : Batch
  along : Batch
  side : Batch
  slant : Batch
  outside : Batch

namespace Data
variable (d : Data)

def a := tide d.normal
def b := tide d.radial
def L := tide d.along
def D := tide d.side
def N := tide d.outside
def M := (25*tide d.slant-9*d.L-16*d.D)/24

def C := (d.a-d.L)/(d.a-d.b)
def S := (d.L-d.b)/(d.a-d.b)
def boost := d.M^2/((d.a-d.L)*(d.L-d.b))
def speed := 1-1/d.boost
def mixed := (d.boost*(d.b*d.S+d.a*d.C)-d.D)/(d.boost-1)
def sphere := (d.N-d.boost*d.a+(d.boost-1)*d.C*d.mixed)/((d.boost-1)*d.S)

def Fits (B : Frame) (p : Path) :=
  Shows d.normal (B.tide Tilt.n still) ∧ Shows d.radial (B.tide outward still) ∧
  Shows d.along (B.tide p.along p.u) ∧ Shows d.side (B.tide p.side p.u) ∧
  Shows d.slant (B.tide p.slant p.u) ∧ Shows d.outside (B.tide Tilt.n p.u)

variable {d} {B : Frame} {p : Path}

theorem supply (B : Frame) (p : Path) : ∃ d : Data, d.Fits B p := by
  obtain ⟨a,i⟩ := realizable (B.tide Tilt.n still)
  obtain ⟨b,j⟩ := realizable (B.tide outward still)
  obtain ⟨l,k⟩ := realizable (B.tide p.along p.u)
  obtain ⟨z,m⟩ := realizable (B.tide p.side p.u)
  obtain ⟨r,y⟩ := realizable (B.tide p.slant p.u)
  obtain ⟨t,q⟩ := realizable (B.tide Tilt.n p.u)
  exact ⟨⟨a,b,l,z,r,t⟩,i,j,k,m,y,q⟩

namespace Fits
variable (h : d.Fits B p)
include h

theorem values : d.a = B.S.a ∧ d.b = Tilt.radial B ∧
    d.L = p.L B ∧ d.D = p.D B ∧ d.M = p.M B ∧ d.N = p.N B := by
  obtain ⟨e,f⟩ := rest B
  obtain ⟨u,v,w,q⟩ := p.observations B
  obtain ⟨i,j,k,l,m,n⟩ := h
  refine ⟨i.value.trans e,j.value.trans f,k.value.trans u,l.value.trans v,?_,n.value.trans q⟩
  rw [M,L,D,m.value,w,k.value,u,l.value,v]
  ring

theorem check : d.M ≠ 0 ↔ p.c ≠ 0 ∧ p.s ≠ 0 ∧ B.S.a ≠ Tilt.radial B := by
  rw [h.values.2.2.2.2.1,Path.M]
  simp [p.pos.ne',sub_ne_zero,and_assoc]

theorem gaps :
    d.a-d.L = (B.S.a-Tilt.radial B)*p.c^2 ∧
    d.L-d.b = (B.S.a-Tilt.radial B)*p.s^2 := by
  obtain ⟨a,b,l,_⟩ := h.values
  rw [a,b,l,Path.L]
  constructor
  · linear_combination -B.S.a*p.turn
  linear_combination Tilt.radial B*p.turn

theorem angle (m : d.M ≠ 0) : d.C = p.c^2 ∧ d.S = p.s^2 := by
  have k := sub_ne_zero.mpr (h.check.mp m).2.2
  rw [C,S,h.gaps.1,h.gaps.2,h.values.1,h.values.2.1]
  exact ⟨by field_simp,by field_simp⟩

theorem gamma (m : d.M ≠ 0) : d.boost = p.g^2 := by
  obtain ⟨c,s,j⟩ := h.check.mp m
  have k := sub_ne_zero.mpr j
  rw [boost,h.gaps.1,h.gaps.2,h.values.2.2.2.2.1,Path.M]
  field_simp

theorem velocity (m : d.M ≠ 0) : d.speed = (p.w/p.g)^2 := by
  have z := p.pos
  rw [speed,h.gamma m,div_pow]
  field_simp
  linarith only [p.boost]

theorem moving (m : d.M ≠ 0) : d.boost ≠ 1 ↔ p.w ≠ 0 := by
  rw [h.gamma m,p.boost]
  simp

theorem radial (m : d.M ≠ 0) (v : d.boost ≠ 1) : d.mixed = Tilt.mixed B := by
  have k := (h.moving m).mp v
  obtain ⟨a,b,_,u,_⟩ := h.values
  rw [mixed,h.gamma m,(h.angle m).1,(h.angle m).2,a,b,u,Path.D,p.boost,add_sub_cancel_left]
  field_simp
  ring

theorem angular (m : d.M ≠ 0) (v : d.boost ≠ 1) : d.sphere = Tilt.sphere B := by
  have w := (h.moving m).mp v
  have s := (h.check.mp m).2.1
  rw [sphere,h.gamma m,(h.angle m).1,(h.angle m).2,h.radial m v,h.values.1,
    h.values.2.2.2.2.2,Path.N,p.boost,add_sub_cancel_left]
  field_simp
  ring

end Fits
end Data

end
end Theory.EventGeometry.Crossing.Motion
