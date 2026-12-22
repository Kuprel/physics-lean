import math.EventFlashGates
import math.EventFlashTest

/-!
# A joint realization of the finite and limiting tests

The emitting radius is 5/2 in the witness. The forecast itself
allows every emission radius strictly between 2 and 3 for this
exterior, every source phase and arbitrary in-plane rotations.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

def exampleFlash : Flash vacuum :=
  ⟨5/2,9,by norm_num [vacuum],by norm_num [vacuum],by norm_num [vacuum]⟩

theorem exact_numbers :
    exampleFlash.x = 81 ∧ exampleFlash.shadow = 3/13 ∧
    exampleFlash.orbit.vertical = 1/486 ∧
    exampleFlash.longer = √(2/3:ℝ)*(2*π/(√(1/27:ℝ)-1/27)) ∧
    exampleFlash.shorter = √(2/3:ℝ)*(2*π/(√(1/27:ℝ)+1/27)) := by
  have q : vacuum.Q exampleFlash.x = 2/3 := by
    norm_num [Exterior.Q,Flash.x,exampleFlash,vacuum]
  have a : vacuum.A exampleFlash.x = 1/729 := by
    norm_num [Flash.x,exampleFlash,vacuum]
  have b : vacuum.A vacuum.p = 1/27 := by norm_num [vacuum]
  have v : exampleFlash.ω = 1/27 := by rw [Flash.ω,a]; norm_num
  have w : exampleFlash.orbit.vertical = 1/486 := by
    rw [Flash.orbit,Site.vertical,vacuum.site_q]
    change vacuum.A exampleFlash.x/vacuum.Q exampleFlash.x = _
    rw [q,a]; norm_num
  have x : exampleFlash.x = 81 := by norm_num [Flash.x,exampleFlash]
  refine ⟨x,?_,w,?_,?_⟩
  · rw [Flash.shadow,b,a,q,x]; norm_num
  · rw [Flash.longer,b,v,Flash.clock,q]
  · rw [Flash.shorter,b,v,Flash.clock,q]

end
end Theory.EventGeometry.Spherical.Optics
