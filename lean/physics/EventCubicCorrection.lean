import math.EventCubicCorrection
import physics.EventSaturationProfile

/-!
# Corrections vanishing to third order at the receiver

Every difference of two trial profiles is divisible by the
cube of the displacement. Restricting the finite corrections
to this same form protects the quadratic energy margin.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

def profile (n : ℕ) := shift (basic n)

theorem initial (n : ℕ) : (profile n).val 20 = (0,-1/8020) := by
  rw [profile,shifted,fixed]
  simp

theorem decomposition (n : ℕ) :
    cube ((n:ℝ) • basic n) = profile 0 - profile n := by
  apply ext
  intro r
  rw [third]
  change (r-20)^3*((n:ℝ)*((basic n).val r).1) =
    ((profile 0).val r).1-((profile n).val r).1
  simp only [profile,shifted,value,main,fade,Nat.cast_zero,zero_mul,add_zero,div_one]
  field_simp
  ring

theorem quadratic (n : ℕ) {r : ℝ} (h : |r-20| ≤ 1) :
    (r-20)^2 ≤ 1+((profile n).val r).1+(r^3+r)*((profile n).val r).2 := by
  have w := bound n h
  rw [P,add_sub_cancel] at w
  exact w

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
