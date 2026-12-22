import math.SlabProfile

/-!
# An explicit order that violates the moment bound

The order is allowed to be very large. It depends only on the
dimensionless scaled displacement. No lattice, period or numerical
evaluation enters this estimate.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Real

def order (z : ℝ) := ⌈exp (13*z)⌉₊

end
end Theory.SlabDifference
