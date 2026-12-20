import math.EventCrossingAxes

/-!
# What the two laboratories measure

The moments along and perpendicular to the velocity contain the
unknown boost. The mixed term reveals it independently of the
curvature of the purely spatial planes.
-/
namespace Theory.EventGeometry.Crossing.Motion
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Optics Spherical.Radial

variable (B : Frame)

theorem rest :
    B.tide Tilt.n still = B.S.a ∧ B.tide outward still = Tilt.radial B := by
  refine ⟨(laws B).1,?_⟩
  simp [Frame.tide_eq,Site.wedges,Frame.extra,outward,still,Tilt.radial]
  ring

theorem different (h : B.e ≤ 0) : Tilt.radial B < B.S.a := by
  have e := div_nonpos_of_nonpos_of_nonneg h B.pos.le
  exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg e B.S.hr.le) B.S.ha.le)) B.S.bending

theorem form (v w : V) :
    B.tide v w =
      Tilt.radial B*(v 0*w 1-v 1*w 0)^2 +
      B.S.a*((v 0*w 2-v 2*w 0)^2+(v 0*w 3-v 3*w 0)^2) -
      Tilt.mixed B*((v 1*w 2-v 2*w 1)^2+(v 1*w 3-v 3*w 1)^2) +
      Tilt.sphere B*(v 2*w 3-v 3*w 2)^2 := by
  rw [Frame.tide_eq,Site.wedges,Frame.extra,Tilt.radial,Tilt.mixed,Tilt.sphere]
  ring

namespace Path
variable (p : Path)

def L := Tilt.radial B*p.c^2+B.S.a*p.s^2
def D := p.g^2*(Tilt.radial B*p.s^2+B.S.a*p.c^2)-p.w^2*Tilt.mixed B
def M := p.g*p.c*p.s*(B.S.a-Tilt.radial B)
def N := p.g^2*B.S.a-p.w^2*p.c^2*Tilt.mixed B+p.w^2*p.s^2*Tilt.sphere B

theorem path_law (j k : ℝ) :
    B.tide (p.axis j k) p.u = j^2*p.L B + k^2*p.D B + 2*j*k*p.M B := by
  obtain ⟨x,y,z⟩ := p.wedges j k
  rw [form,x,y,z,show p.axis j k 2 = 0 from rfl,show p.u 2 = 0 from rfl,L,D,M]
  ring

theorem observations :
    B.tide p.along p.u = p.L B ∧ B.tide p.side p.u = p.D B ∧
    B.tide p.slant p.u = (9*p.L B+16*p.D B+24*p.M B)/25 ∧
    B.tide Tilt.n p.u = p.N B := by
  refine ⟨by norm_num [along,p.path_law],by norm_num [side,p.path_law],?_,?_⟩
  · rw [slant,p.path_law]; ring
  rw [form,N]
  simp [u,Tilt.n]
  ring

theorem radial_law :
    B.tide Tilt.n p.u - B.S.a =
      p.w^2*(p.c^2*(B.S.a - Tilt.mixed B)+p.s^2*(B.S.a + Tilt.sphere B)) := by
  rw [(p.observations B).2.2.2,N,p.boost]
  linear_combination -(p.w^2*B.S.a)*p.turn

end Path

end
end Theory.EventGeometry.Crossing.Motion
