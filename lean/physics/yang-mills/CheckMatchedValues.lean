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

/-- A single matched run with a successful bounded-size test per group suffices. -/
theorem matched_of_one_test
    (source : ∀ g : GaugeGroup, g.IsSimple → ∃ run : Construction g,
      Nonempty (MatchedRun run) ∧ BoundedCubeTest run.family) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨run,⟨w⟩,t⟩ := source G.val G.property
  obtain ⟨k,hk,e⟩ := test_of_exponential (test_exponential w.trajectory t)
  obtain ⟨M,_,v⟩ := matched_partition_select (G := G) w hk e
  exact ⟨M,rate k, rate_pos (by positivity),v⟩

theorem matched_of_test (construction : MatchingExistence)
    (estimate : ∀ g : GaugeGroup, g.IsSimple → ∀ {run : Construction g},
      MatchedRun run → BoundedCubeTest run.family) : MatchedGap := by
  apply matched_of_one_test
  intro g hg
  obtain ⟨run,⟨w⟩⟩ := construction g hg
  exact ⟨run,⟨w⟩,estimate g hg w⟩

end Reflected
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.matched_of_one_test
#print axioms WilsonPublicCheck.Reflected.matched_of_test
