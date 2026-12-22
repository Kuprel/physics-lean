import math.OrbitComplement
import math.ModularVector
import math.LocalModularActions

/-!
# Unitary extensions and the two commuting actions

A local partial isometry from the support of b moves that support
by the vacuum modular group. Apply the same argument to the
complementary vector to fill the orthogonal complement.
-/
namespace Theory.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy

theorem inverse_mem (ha : Standard M a) (hx : x ∈ orbitSpace M b) (s : ℝ) :
    ((flow M a b).U s).symm x ∈ orbitSpace M b := by
  have h : ((flow M a b).U s).symm x = (flow M a b).U (-s) x := by
    rw [LinearIsometryEquiv.symm_apply_eq,← Stone.Flow.add,add_neg_cancel,Stone.Flow.zero]
  rw [h]
  exact flow_mem ha hx _

end
end Theory.RelativeGraph.Resolvent
