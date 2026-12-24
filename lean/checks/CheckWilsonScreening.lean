import math.WilsonScreens
import math.WilsonAdjoint

/-!
# Screened charges have a bounded potential

The theorem is known since 1987 (Evertz, Jansen, Kastrup, Fredenhagen and Marcu). The proof in Lean
is different. The action uses a unitary representation, and P is any limit of cubic periodic
lattices of even side in a dimension d ≥ 3.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening

#check @Screen
#check @Screen.bounded
#check @rotation_bounded
#check @adjoint_bounded
#check @gluon_bounded

#print axioms Screen.loops_pos
#print axioms Screen.tendsto
#print axioms Screen.bounded
#print axioms Screen.tension_zero
#print axioms rotation_bounded
#print axioms adjoint_bounded
#print axioms gluon_bounded

end Theory.WilsonScreening
