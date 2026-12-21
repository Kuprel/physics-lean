import math.WallCentral
import math.WilsonDiffusion

/-!
# The spatial profile of a translated unit difference

The mass sets the spatial unit. The normalized autocorrelation
of the difference has a polynomial of degree six in the scaled
displacement.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

open WilsonInvariant.Data

def amplitude (s : ℝ) := shape (s^2)
def envelope (s : ℝ) := exp (-(s^2)/2)

def polynomial (s : ℝ) := 1 - 11/5*s^2 + 19/35*s^4 - 1/35*s^6
def signal (s : ℝ) := polynomial s * envelope s
def velocity (s : ℝ) := (-(7/3)*s+14/15*s^3-1/15*s^5)*envelope s

theorem envelope_deriv (s : ℝ) : HasDerivAt envelope (-s*envelope s) s := by
  have h := (hasDerivAt_id' s).pow 2
  refine ((h.neg.div_const 2).exp).congr_deriv ?_
  simp [envelope]
  ring

theorem first (s : ℝ) : HasDerivAt amplitude (velocity s) s := by
  have h := (hasDerivAt_id' s).pow 2
  have d := ((hasDerivAt_const s (1:ℝ)).sub ((h.const_mul 2).div_const 3)).add
    ((h.pow 2).div_const 15)
  refine (d.mul (envelope_deriv s)).congr_deriv ?_
  simp [velocity]
  ring

theorem second (s : ℝ) : HasDerivAt velocity (-(7/3)*signal s) s := by
  have h := hasDerivAt_id' s
  have d := ((h.const_mul (-(7/3))).add ((h.pow 3).const_mul (14/15))).sub
    ((h.pow 5).const_mul (1/15))
  refine (d.mul (envelope_deriv s)).congr_deriv ?_
  simp [signal,polynomial]
  ring

def coarse (s h : ℝ) := -central amplitude s h / (7/3*h^2)

theorem coarse_limit (s : ℝ) :
    Tendsto (coarse s) (𝓝[>] (0:ℝ)) (𝓝 (signal s)) := by
  have k := (central_limit first (second s)).neg.div_const (7/3)
  rw [show -(-(7/3)*signal s)/(7/3) = signal s by ring] at k
  apply k.congr
  intro h
  unfold coarse
  ring

end
end Theory.WallGradient
