import math.PairObservations
import math.PairOperators
import physics.SectorPaths
import physics.PairExtensions
import physics.LocalTableActions
import physics.TestExtension
import math.ObservedTests

namespace Theory.PairOperators
noncomputable section
open Set StateCount PairTables PairFromModel ThreeDimensions TwoBits PairCenter
open QubitFromModel Axioms Laboratory Reconstruction
open scoped Matrix.Norms.Elementwise

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [Group H]
    {ρ : G →* (V →L[ℝ] V)} {S : Set V} {F : ℕ → StateCount.System}
    (M : Model ρ S F H) {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)

include hk in
theorem paths (a11 : PureTransport (linear (M.changes K)) (M.states K)) : QuantumLinks.PairPaths (M.states K) (M.changes K) := by
  apply SectorPaths.pair_paths _ a11
  intro g
  have eq : (PureReachability.equiv (linear (M.changes K))
      ⟨_,mem_range_self g⟩).toAffineEquiv = g.val :=
    AffineEquiv.ext (evaluation M hk g)
  exact (congrArg (fun a => a ∈ M.changes K) eq).mpr g.property

end
end Theory.PairOperators
