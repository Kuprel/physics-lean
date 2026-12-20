import math.EventCrossingDensity

/-!
# A moving lab with unknown speed and angle

Write the spatial part of the four-velocity as w times a unit
direction with radial and tangential components c and s. Neither
the speed nor these two components are data for the decoder.
-/
namespace Theory.EventGeometry.Crossing.Motion
noncomputable section
open Real Set Filter Topology

open Orbital Spherical Spherical.Optics Spherical.Radial

def outward : V := ![0,1,0,0]

structure Path where
  g : ℝ
  w : ℝ
  c : ℝ
  s : ℝ
  pos : 0 < g
  boost : g^2 = 1 + w^2
  turn : c^2 + s^2 = 1

namespace Path
variable (p : Path)

def tilted := p.w ≠ 0 ∧ p.c ≠ 0 ∧ p.s ≠ 0

def u : V := ![p.g,p.w*p.c,0,p.w*p.s]
def axis (j k : ℝ) : V :=
  ![j*p.w,j*p.g*p.c-k*p.s,0,j*p.g*p.s+k*p.c]

def along := p.axis 1 0
def side := p.axis 0 1
def slant := p.axis (3/5) (4/5)

theorem timelike : eta p.u p.u = -1 ∧ 0 < p.u 0 ∧ eta Tilt.n p.u = 0 := by
  simp [u,eta,Tilt.n,p.pos]
  linear_combination p.w^2*p.turn - p.boost

theorem plane (j k : ℝ) :
    eta (p.axis j k) p.u = 0 ∧ eta (p.axis j k) Tilt.n = 0 ∧
      eta (p.axis j k) (p.axis j k) = j^2+k^2 := by
  simp [u,axis,eta,Tilt.n]
  constructor
  · linear_combination (j*p.g*p.w)*p.turn
  linear_combination (j^2*p.g^2+k^2)*p.turn + j^2*p.boost

theorem orthogonal :
    eta p.along p.side = 0 ∧ eta p.along p.along = 1 ∧ eta p.side p.side = 1 ∧
      eta p.slant p.slant = 1 ∧ p.slant = (3/5:ℝ) • p.along + (4/5:ℝ) • p.side := by
  refine ⟨?_,by norm_num [along,(p.plane _ _).2.2],by norm_num [side,(p.plane _ _).2.2],
    by norm_num [slant,(p.plane _ _).2.2],?_⟩
  · simp [eta,along,side,axis]
    ring
  funext i
  fin_cases i <;> simp [slant,along,side,axis] <;> ring

theorem wedges (j k : ℝ) :
    p.axis j k 0*p.u 1 - p.axis j k 1*p.u 0 = -j*p.c+k*p.g*p.s ∧
    p.axis j k 0*p.u 3 - p.axis j k 3*p.u 0 = -j*p.s-k*p.g*p.c ∧
    p.axis j k 1*p.u 3 - p.axis j k 3*p.u 1 = -k*p.w := by
  simp [u,axis]
  refine ⟨?_,?_,?_⟩
  · linear_combination -j*p.c*p.boost
  · linear_combination -j*p.s*p.boost
  linear_combination -k*p.w*p.turn

end Path

end
end Theory.EventGeometry.Crossing.Motion
