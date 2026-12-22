import math.VacuumPowers
import physics.ModularAnalytic

/-!
# The bounded transform for the vacuum

The real closure of the Tomita pairs and the graph in the Hilbert
direct sum describe the same pairs. Thus the full vacuum KMS theorem
determines the same group as the functional calculus of the graph.
-/
namespace Theory.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open VacuumAlgebra ImaginaryTime

theorem identify (ha : Standard M a) (F : Stone.Flow H)
    (h : ∀ x y, VacuumAlgebra.modular a M x y → Imaginary F x y) (t : ℝ) :
    (flow M a a).U t = F.U t :=
  ImaginaryTime.unique (implements ha ha)
    (show Implements F (C M a a) from fun x => h _ _ (vacuum_modular ha x)) t

end
end Theory.RelativeGraph.Resolvent
