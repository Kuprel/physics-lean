import math.UnsolvedTargets
import CheckNovember
import YangMills.PerturbativeMatching
import CheckMass
import CheckScale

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

/-- The type in the public perturbative matching theorem. The local
verification imports the definitions alone. -/
def MatchingExistence : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ run : Wilson.Construction g, Nonempty (MatchedRun run)

/-- A compact matrix group with simple nonabelian Lie algebra, a matched
Wilson construction and a choice of periods. No infrared bound is a field. -/
structure MatchedModel (G : {g : GaugeGroup // g.IsSimple}) where
  run : Wilson.Construction G.val
  matching : MatchedRun run
  periods : ℕ → ℕ
  increasing : StrictMono periods

variable {G : {g : GaugeGroup // g.IsSimple}}

/-- Forgetting the additional expansion data preserves the actual refinement. -/
def MatchedModel.model (M : MatchedModel G) : NovemberModel G :=
  ⟨maxwellReference G.val, M.run, M.matching.realizes, M.periods, M.increasing⟩

def MatchedModel.hierarchy (M : MatchedModel G) : Hierarchy M.run.family :=
  (M.run.refine M.periods M.increasing).hierarchy

def MatchedModel.spectrum (M : MatchedModel G) : Set ℝ :=
  operatorEnergies M.hierarchy

/-- The U18 statement instantiated with the public Wilson definitions.
The spectrum comes from the very refinement selected by the periods. -/
abbrev MatchedGap : Prop :=
  UnsolvedTargets.yangMillsGap (fun g : GaugeGroup => g.IsSimple) Wilson.Construction
    (fun _ run => MatchedRun run)
    (fun _ run p hp => operatorEnergies (run.refine p hp).hierarchy)

/-- Bundling the witnesses changes neither the spectral conditions nor
the chosen theory. This equivalence uses no existence or gap hypothesis. -/
theorem matched_target :
    MatchedGap ↔ SpectralMass.massGap MatchedModel (fun _ M => M.spectrum) := by
  constructor
  · intro h G
    obtain ⟨run,⟨matchData⟩,p,hp,s⟩ := h G.val G.property
    exact ⟨⟨run,matchData,p,hp⟩,s⟩
  · intro h g hg
    obtain ⟨M,s⟩ := h ⟨g,hg⟩
    exact ⟨M.run,⟨M.matching⟩,M.periods,M.increasing,s⟩

/-- Recover all the matching assertions at the exact refinement in U18. -/
def MatchedModel.refinement (M : MatchedModel G) :
    MatchedRefinement M.matching.reference M.matching.lattice M.matching.kernels
      M.periods (M.run.refine M.periods M.increasing) :=
  M.matching.refinement M.periods M.increasing

theorem MatchedModel.properties (M : MatchedModel G) :
    M.hierarchy.Reconstructed ∧ M.hierarchy.OperatorProductExpansion ∧
    Nonempty M.hierarchy.StressWardLaws ∧
    CorrelationExpansion M.matching.reference M.refinement.measurement ∧
    OPEExpansion M.matching.reference M.refinement.measurement ∧
    0 ∈ M.spectrum ∧ M.spectrum ⊆ Ici 0 ∧ ∃ e ∈ M.spectrum, 0 < e :=
  ⟨M.refinement.continuum.reconstruction, M.refinement.continuum.ope,
    M.refinement.continuum.ward, M.refinement.correlations,
    M.refinement.operatorProducts, M.model.spectrum_facts⟩

theorem matched_models (a : MatchingExistence) (G : {g : GaugeGroup // g.IsSimple})
    (p : ℕ → ℕ) (hp : StrictMono p) : ∃ M : MatchedModel G, M.periods = p := by
  obtain ⟨run,⟨m⟩⟩ := a G.val G.property
  exact ⟨⟨run,m,p,hp⟩,rfl⟩

theorem matched_finite_mass :
    MatchedGap ↔ ∀ G, ∃ M : MatchedModel G, FiniteMass M.spectrum :=
  matched_target.trans (finite_mass_target MatchedModel (fun _ M => M.spectrum))

/-- Every clause except isolation of zero follows on each matched refinement. -/
theorem matched_gap_iff :
    MatchedGap ↔ ∀ G, ∃ M : MatchedModel G, ∃ Δ : ℝ, 0 < Δ ∧
      Disjoint M.spectrum (Ioo 0 Δ) := by
  rw [matched_target]
  unfold Theory.SpectralMass.massGap
  refine forall_congr' fun G => exists_congr fun M => ?_
  obtain ⟨a,b,c⟩ := M.model.spectrum_facts
  exact ⟨fun h => h.2.2.2, fun h => ⟨a,b,c,h⟩⟩

theorem matched_time_iff :
    MatchedGap ↔ ∀ G, ∃ M : MatchedModel G, CommonTime M.hierarchy := by
  rw [matched_target]
  unfold Theory.SpectralMass.massGap
  exact forall_congr' fun _ => exists_congr fun M =>
    generator_clauses M.model.reconstructed M.model.trace_test.1 M.model.trace_test.2

theorem matched_implies_november (h : MatchedGap) : NovemberTarget := by
  intro G
  obtain ⟨M,a⟩ := matched_target.mp h G
  exact ⟨M.model,a⟩

namespace Reflected
open Wilson WilsonDyadic

/-- Select periods while retaining the matching witness on that run.
An existential, unlabelled output of the weaker target would lose it. -/
theorem matched_partition_select {run : Construction G.val}
    (w : MatchedRun run) {k : ℕ} (hk : 0 < k) (e : PartitionTest run.family k) :
    ∃ M : MatchedModel G, M.run = run ∧ Disjoint M.spectrum (Ioo 0 (rate k)) := by
  obtain ⟨K,t⟩ := e
  obtain ⟨p,hp,y⟩ := extraction_of_frequently_atTop t
  let M : MatchedModel G := ⟨run,w,p,hp⟩
  refine ⟨M,rfl,gap_from_partition w.trajectory w.fixedPeriodLimits M.model.strict
    M.refinement.continuum hk ⟨K,?_⟩⟩
  apply (frequently_curry_iff _).mpr
  exact Eventually.frequently (Eventually.of_forall fun j => y ((run.refine p hp).indices j))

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

#print axioms WilsonPublicCheck.MatchedModel.properties
#print axioms WilsonPublicCheck.matched_target
#print axioms WilsonPublicCheck.matched_models
#print axioms WilsonPublicCheck.matched_finite_mass
#print axioms WilsonPublicCheck.matched_gap_iff
#print axioms WilsonPublicCheck.matched_time_iff
#print axioms WilsonPublicCheck.matched_implies_november
#print axioms WilsonPublicCheck.Reflected.matched_partition_select
#print axioms WilsonPublicCheck.Reflected.matched_of_one_test
#print axioms WilsonPublicCheck.Reflected.matched_of_test
