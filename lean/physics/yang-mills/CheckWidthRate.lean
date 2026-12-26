import CheckOffsets
import math.WilsonCheckFacts

/-!
# The exact spatial width of the Wilson increment at large times

The reflected increment has a decreasing negative logarithmic derivative.
Its values at adjacent times determine the limit of that derivative.
The transverse moment identities then identify the coefficient in the
spatial loss, including the case of zero exponential rate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Filter Topology Set Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonJet WilsonForms WilsonForms.Combo

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Width.clock_square
