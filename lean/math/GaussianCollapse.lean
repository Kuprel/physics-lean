import math.GaussianCompactness
import math.Schwarzschild

/-!
# Trapped spheres in an ingoing Gaussian mass model

At a fixed advanced time use the spherical ingoing metric with mass
aspect G E F(r/s)/c⁴. F is the enclosed fraction of the spatial Gaussian.
The model deposits the expectation of the massless packet energy in
this profile. No assertion about a full collapse evolution is needed.
-/
namespace Theory.GaussianCollapse
open GaussianRadii Schwarzschild Real
noncomputable section

def aspect (G c s E r : ℝ) := G * E * enclosed (r/s) / c^4
def expansion (r : ℝ) (X : Fin 4 → ℝ) := 2 * X 1 / r

def Trapped (m r : ℝ) :=
  expansion r ingoingRay < 0 ∧ expansion r (outgoingRay m r) < 0

def HasTrap (G c s E : ℝ) :=
  ∃ r > 0, Trapped (aspect G c s E r) r

variable {G c h s E r : ℝ}

theorem sphere (hr : 0 < r) (m : ℝ) : Trapped m r ↔ r < 2*m := by
  have hi : expansion r ingoingRay < 0 := div_neg_of_neg_of_pos (by norm_num [ingoingRay]) hr
  rw [Trapped, and_iff_right hi, expansion,div_lt_iff₀ hr,zero_mul]
  change 2 * (lapse m r⁻¹ / 2) < 0 ↔ _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), lapse, sub_neg,
    ← div_eq_mul_inv,one_lt_div hr]

end
end Theory.GaussianCollapse
