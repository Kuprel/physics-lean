import CheckMatched
import physics.UnsolvedTargets
import CheckScaleValues

/-!
# The gap on the perturbatively matched Wilson refinement

The construction, the expansions of correlations and operator products,
and the Hamiltonian all use the same volume choice. No uniqueness of
infinite volume limits is assumed.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory YangMills PerturbativeMatching Set Filter Topology
noncomputable section

variable {G : {g : GaugeGroup // g.IsSimple}}

namespace Reflected
open Wilson WilsonDyadic

/-- For a given gauge group a single matched run with a successful
bounded-size test suffices. Such a model for every simple group is the
target `MatchedGap` (`matched_gap_iff`). Some groups with a disconnected
image fail the test (`CheckScale`), so they need another argument. -/
theorem matched_of_one_test {run : Construction G.val} (w : MatchedRun run)
    (t : BoundedCubeTest run.family) :
    ∃ M : MatchedModel G, ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  obtain ⟨k,hk,e⟩ := test_of_exponential (test_exponential w.trajectory t)
  obtain ⟨M,_,v⟩ := matched_partition_select (G := G) w hk e
  exact ⟨M,rate k, rate_pos (by positivity),v⟩

theorem matched_of_test (construction : ∃ run : Construction G.val, Nonempty (MatchedRun run))
    (estimate : ∀ {run : Construction G.val}, MatchedRun run → BoundedCubeTest run.family) :
    ∃ M : MatchedModel G, ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  obtain ⟨_,⟨w⟩⟩ := construction
  exact matched_of_one_test w (estimate w)

end Reflected
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.matched_of_one_test
#print axioms WilsonPublicCheck.Reflected.matched_of_test
