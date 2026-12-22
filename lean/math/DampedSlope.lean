import math.DampedEquation
import math.LaplaceSpread
import math.LaplaceContinuum
import math.LaplaceStrict

/-!
# Strict bounds on the logarithmic slope of the reduced energy

The first two moments determine the slope and its derivative. The
continuum above the threshold makes both comparisons strict.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

def estimate (A : Data) (t : ℝ) := A.X t / A.Y t - 7/(2*t)

theorem reduced_pos (A : Data) (p : 0 < t) : 0 < reduced A t :=
  mul_pos (by unfold factor; positivity) (A.pos _ p)

theorem estimate_diff (A : Data) (p : 0 < t) :
    HasDerivAt (estimate A)
      (estimate A t^2 - (A.localMass t^2 + 35/4/t^2)) t := by
  have e := (hasDerivAt_const t (7:ℝ)).div ((hasDerivAt_id' t).const_mul 2) (by positivity)
  refine (((A.dx t p).div (A.dy t p) (A.pos _ p).ne').sub e).congr_deriv ?_
  have h := A.pos _ p
  simp only [estimate,← A.mass_eq p]
  field_simp
  ring

theorem estimate_limit (A : Data) : Tendsto (estimate A) atTop (𝓝 A.rate) := by
  have e := A.slope_limit.sub (tendsto_const_nhds (x:=(7:ℝ)) |>.div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  rw [sub_zero] at e
  exact e

end
end Theory.DampedRadial
