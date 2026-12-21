import math.MassTiltLimit
import math.EnergyEdge

/-!
# The exact comparison with the mass reading

Removing only the lowest exponential can leave a zero coefficient
when there is no atom. Dividing by the whole mass reading yields a
strictly positive limit whenever the rate is positive.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}
variable {μ : Measure ℝ} {m : ℝ}

def amplitude (m : ℝ) := 15*m^2*MassProfile.profile m 0

theorem amplitude_pos (h : 0 < m) : 0 < amplitude m :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h))
    (MassProfile.pos le_rfl zero_le_one (.inr h))

theorem Admissible.asymptotic (d : Admissible A) :
    Tendsto (fun t => t^3*√t*A.Y t / reading A t) atTop (𝓝 (amplitude A.rate)) := by
  obtain ⟨μ,r⟩ := d.measure
  have v := d.power.law r
  have w := v.asymptotic r A.rate_nonneg (d.power.support v) (d.power.least v).1
  refine (d.power.ratio.mul w).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t h
  have p := d.power.scalar_pos h
  field_simp

theorem Admissible.reading_pos (d : Admissible A) (p : 1 ≤ t) : 0 < reading A t := by
  obtain ⟨μ,r⟩ := d.measure
  exact MassUV.endpoint_pos r (d.power.least (d.power.law r)).1 p

end
end Theory.RadialEnergy
