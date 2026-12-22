import math.BMNWrapShifted

/-!
# Closed normalized integrals for the quadratic and quartic denominators
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {r q : ℝ}

theorem poles (hq : 0 < q) :
    Mass (pole q 1) (1/(2*q)) ∧ Mass (pole q 2) (1/(4*q^3)) ∧
    Mass (pole q 3) (3/(16*q^5)) ∧ Mass (pole q 4) (5/(32*q^7)) := by
  have a := pole_one hq
  have b : Primitive (pole q 2) (1/(4*q^3)) := by
    apply (pole_step (n := 0) hq a).congr (fun _ => rfl)
    push_cast
    ring
  have c : Primitive (pole q 3) (3/(16*q^5)) := by
    apply (pole_step (n := 1) hq b).congr (fun _ => rfl)
    push_cast
    ring
  have d : Primitive (pole q 4) (5/(32*q^7)) := by
    apply (pole_step (n := 2) hq c).congr (fun _ => rfl)
    push_cast
    ring
  exact ⟨pole_mass a,pole_mass b,pole_mass c,pole_mass d⟩

end
end Theory.PlaneWave.Wrapping
