import CheckHamiltonian
import problems.math.UnsolvedTargets

/-!
# The project mass gap target for the October Wilson specification

Every spectrum in the target is that of a reconstructed hierarchy in a
Wilson limit. The existence input has exactly the public October type.
The dynamical premise of the last theorem remains open.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- An October witness has the Wilson convergence, reconstruction, OPE
and nonfree trace test on exactly the indicated refinement. -/
structure OctoberModel (G : {g : GaugeGroup // g.IsSimple}) where
  family : WilsonFamily G.val
  regular : WilsonRegularity family
  periods : ℕ → ℕ
  increasing : StrictMono periods
  indices : ℕ → ℕ
  refining : StrictMono indices
  hierarchy : Hierarchy family
  properties : hierarchy.Properties (periods ∘ indices)

/-- Instantiation of the spectral problem for the October public specification. -/
def OctoberTarget : Prop :=
  UnsolvedTargets.massGap OctoberModel (fun _ m => operatorEnergies m.hierarchy)

theorem october_models (construction : JointExistence) (G : {g : GaugeGroup // g.IsSimple})
    (p : ℕ → ℕ) (hp : StrictMono p) : ∃ m : OctoberModel G, m.periods = p := by
  obtain ⟨C,hC,limit⟩ := construction G.val G.property
  obtain ⟨q,hq,T,k⟩ := limit p hp
  exact ⟨⟨C,hC,p,hp,q,hq,T,k⟩,rfl⟩

/-- There must be one witness per simple group. Neither the time bound
nor the Wilson family is required to be uniform across groups. -/
theorem october_iff :
    OctoberTarget ↔ ∀ G, ∃ m : OctoberModel G, Excited m.hierarchy ∧ CommonTime m.hierarchy := by
  unfold OctoberTarget UnsolvedTargets.massGap
  exact forall_congr' fun _ => exists_congr fun m => operator_criterion m.properties.reconstruction

/-- The October public statement supplies a family and convergent volumes.
Nontriviality and the common time estimate are additional here. -/
theorem october_from_construction (construction : JointExistence)
    (dynamics : ∀ G (m : OctoberModel G), Excited m.hierarchy ∧ CommonTime m.hierarchy) :
    OctoberTarget := by
  apply october_iff.mpr
  intro G
  obtain ⟨m,_⟩ := october_models construction G id strictMono_id
  exact ⟨m,dynamics G m⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.october_iff
#print axioms WilsonPublicCheck.october_from_construction
