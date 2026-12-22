import math.LightFrontFock

/-!
# The Weyl operators of an actual null cut

The algebra is characterized by all displacements with real data in
the translated subspace. This description is independent of the
orthogonal-coordinate choices used to construct a tensor product.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open ScalarPlane CyclicIsometry

namespace Cut

def form : One →+ One →+ ℂ where
  toFun x := AddMonoidHom.mk' (fun y => ⟪x,y⟫_ℂ) (inner_add_right x)
  map_zero' := AddMonoidHom.ext fun y => inner_zero_left y
  map_add' x y := AddMonoidHom.ext fun z => inner_add_left x y z

theorem herm (x y) : form y x = conj (form x y) := (inner_conj_symm (𝕜:=ℂ) y x).symm

end Cut

end
end Theory.LightFront
