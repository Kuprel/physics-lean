import math.NullPolarization

/-!
# Mixed matrix elements of the modular Hamiltonian

The coefficient of a coherent overlap and the Weyl characteristic
function have the same factor. Keep this factor complex until the
last step, to include interference between arbitrary phases.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

open Theory.NullStress.Core
variable (v w : Core) (C : Cut) (B : Region) (m t : ℝ)

def energy (v w : Core) (C : Cut) (B : Region) (t : ℝ) :=
  I * deriv (v.coefficient w C (B.moveBy C t)) 0

theorem energy_mix :
    energy v w C B t = combine (energy (sumLabel v w) (sumLabel v w) C B t)
      (energy (diffLabel v w) (diffLabel v w) C B t)
      (energy (both v w) (both v w) C B t) := by
  have ha := (coefficient_diff C B t (sumLabel v w) (sumLabel v w)).hasDerivAt
  have hb := (coefficient_diff C B t (diffLabel v w) (diffLabel v w)).hasDerivAt
  have hd := (coefficient_diff C B t (both v w) (both v w)).hasDerivAt
  have j := ((ha.sub hb).add (((hd.sub ha).sub hb).const_mul I)).div_const 4
  unfold energy
  rw [funext (coefficient_mix v w C (B.moveBy C t))]
  unfold combine
  try simp only [Pi.sub_def,Pi.add_def] at j
  rw [j.deriv]
  ring

end LinearDomain

end
end Theory.NullStress
