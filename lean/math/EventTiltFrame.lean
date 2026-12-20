import math.EventRadialRealization
import math.EventRadialMatter

/-!
# Four tidal projections in one moving laboratory

Choose the velocity with time, radial and tangential components
3, 2 and 2 relative to the static orthonormal frame. Its spatial
axes are obtained by the corresponding pure boost. A fourth setting
in the radial and tangential plane resolves the mixed entry.
-/
namespace Theory.EventGeometry.Crossing.Tilt
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Radial Spherical.Optics

def radial (B : Frame) := B.S.l+(B.e/B.d)*B.S.r*B.S.a
def mixed (B : Frame) := B.S.a+(B.e/B.d)*B.S.f*B.S.r⁻¹
def sphere (B : Frame) := (1-B.S.f)*B.S.r⁻¹^2

def u : V := ![3,2,0,2]
def x : V := ![2,2,0,1]
def z : V := ![2,1,0,2]
def n : V := ![0,0,1,0]
def y : V := ![14/5,2,0,11/5]

theorem frame :
    eta u u = -1 ∧ 0 < u 0 ∧ eta x x = 1 ∧ eta z z = 1 ∧ eta n n = 1 ∧
    eta x u = 0 ∧ eta z u = 0 ∧ eta n u = 0 ∧
    eta x z = 0 ∧ eta x n = 0 ∧ eta z n = 0 ∧
    eta y y = 1 ∧ eta y u = 0 ∧ y = (3/5 : ℝ) • x + (4/5 : ℝ) • z := by
  simp [eta,u,x,y,z,n]
  norm_num

theorem channels (B : Frame) :
    B.tide x u = 4*radial B + B.S.a - 4*mixed B ∧
    B.tide z u = radial B + 4*B.S.a - 4*mixed B ∧
    B.tide y u = (4*radial B + 25*B.S.a - 4*mixed B)/25 ∧
    B.tide n u = 9*B.S.a - 4*mixed B + 4*sphere B := by
  simp [Frame.tide_eq,Site.wedges,Frame.extra,radial,mixed,sphere,u,x,y,z,n]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem stress {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F) :
    let B := U.frame F h
    sphere B - 2*mixed B = U.density F.o / F.o^2 ∧
      2*B.S.a - sphere B = U.pressure F.o / F.o^2 ∧
      radial B + B.S.a + mixed B = U.transverse F.o / F.o^2 := by
  have d := U.at_receiver F
  have r := radial_pos (F.inner.trans F.span)
  simp only [sphere,mixed,radial,Factor.frame,sqrt_sq r.le,Factor.site,scale,
    Flash.orbit,Exterior.site,Factor.density,Factor.transverse,Factor.pressure,Flash.x]
  exact ⟨by field_simp; ring,by field_simp; ring,by field_simp; ring⟩

end
end Theory.EventGeometry.Crossing.Tilt
