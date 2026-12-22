import math.BMNWrapIntegrals
import physics.BMNWrapShifted

/-!
# Closed normalized integrals for the quadratic and quartic denominators
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {r q : ℝ}

theorem box_mass (hr : 0 < r) : Mass (fun x => 1/box r x) (1/(12*r*depth r)) := by
  have p := (arc_primitive hr).scale (1/(6*r))
  have t := (log_primitive hr).scale (1/(12*center))
  have k := depth_pos r
  have v := center_pos
  refine Primitive.mass (((p.add t).scale (1/(2*depth r))).congr ?_ ?_) ?_ ?_
  · intro x
    have := box_pos hr x
    field_simp
    ring
  · field_simp
    ring
  · intro x
    simp [box,show (-x)^4=x^4 by ring]
  exact fun x => div_nonneg zero_le_one (box_pos hr x).le

theorem box_square (hr : 0 < r) : Mass (fun x => x^2/box r x) (1/(36*r)) := by
  have p := (arc_primitive hr).scale (1/(6*r))
  have t := (log_primitive hr).scale (-1/(12*center))
  have v := center_pos
  refine Primitive.mass (((p.add t).scale (1/6)).congr ?_ ?_) ?_ ?_
  · intro x
    have := box_pos hr x
    field_simp
    ring
  · field_simp
    ring
  · intro x
    simp [box,show (-x)^4=x^4 by ring]
  exact fun x => div_nonneg (sq_nonneg _) (box_pos hr x).le

theorem box_linear (hr : 0 < r) (a b : ℝ) :
    Mass (fun x => (a*x^2+b)/box r x) ((a*depth r+3*b)/(36*r*depth r)) := by
  apply (((box_square hr).scale a).add ((box_mass hr).scale b)).congr
  · exact Eventually.of_forall fun _ => by ring
  have := depth_pos r
  field_simp
  ring

end
end Theory.PlaneWave.Wrapping
