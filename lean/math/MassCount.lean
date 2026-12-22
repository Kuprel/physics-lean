import math.MassProbe
import math.MassCut

/-!
# From quadratic mass moments to counts on closed intervals

The test at squared radius two already proves local finiteness.
Forward and backward differences at squared radius one bracket
the count, before passing to any limit.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

def count (μ : Measure ℝ) (t : ℝ) := μ.real (Iic t⁻¹)

def change (μ : Measure ℝ) (t c h : ℝ) :=
  quadraticMoment μ t (c+2*h) - 2*quadraticMoment μ t (c+h) + quadraticMoment μ t c

end
end Theory.MassUV
