import math.EnergyScalar
import math.RadialShellFlow

/-!
# Direct inversion of the energy measure

Two time derivatives of radial primitives recover the energy itself.
At each mass the scalar square-root factor becomes the fifth power
of spatial momentum.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

theorem Sixth.scalar_diff (d : Sixth A) (p : 0 < t) :
    HasDerivAt (scalar A) (-(t*primitive A.Y t)/15) t :=
  (d.first.diff (n:=2) (by decide) p).div_const 15

end
end Theory.RadialEnergy
