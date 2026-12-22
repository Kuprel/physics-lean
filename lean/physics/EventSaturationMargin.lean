import math.EventSaturationMargin

/-!
# A perturbation tangent to equality in the radial null condition

The multiplier of the optical weight is 1 + f. For the given halo,
outward decrease of the radial factor requires
1 + f + (r³ + r) f' ≥ 0.
The linear and quadratic coefficients of f are chosen so that
the constant and linear terms in this expression vanish at r = 20.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

def b₁ : ℝ := 601/8020^2
def b (t : ℝ) := -1/8020+b₁*t

theorem rangeB {t : ℝ} (h : |t| ≤ 1) : b t < 0 ∧ |b t| ≤ 1 := by
  rw [b,b₁,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp h
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem grazing {t : ℝ} (h : |t| ≤ 1) : 0 ≤ 1+t*b t + P t*(b t+t*b₁) := by
  have a : 1+t*b t + P t*(b t+t*b₁) =
      t^2*(601*2403-8020*60+(1202*60-8020)*t+1202*t^2)/8020^2 := by
    unfold b b₁ P
    ring
  rw [a]
  have c : 0 ≤ 601*2403-8020*60+(1202*60-8020)*t+1202*t^2 := by
    linarith only [(abs_le.mp h).1,sq_nonneg t]
  positivity

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
