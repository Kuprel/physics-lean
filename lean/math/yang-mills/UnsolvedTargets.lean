import CheckNovember
import YangMills.PerturbativeMatching

/-!
# Yang–Mills existence and mass gap

Use the November Wilson matching interface for the ultraviolet requirements
of Jaffe and Witten, §4. The period sequence, refinement and selected phase
determine the same theory for every part of the assertion.
-/

set_option autoImplicit false
noncomputable section

namespace WilsonPublicCheck
open YangMills PerturbativeMatching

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

end WilsonPublicCheck

namespace UnsolvedTargets
open WilsonPublicCheck

-- U18 yang-mills-gap
def yangMillsGap : Prop :=
  Theory.SpectralMass.massGap MatchedModel (fun _ M => M.spectrum)

end UnsolvedTargets
end
