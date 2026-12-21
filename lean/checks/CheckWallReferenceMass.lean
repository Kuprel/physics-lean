import checks.CheckWallReference

/-!
# Separating the full spectral reading from the first exponential

For the same model and spatial axis, the full reading characterizes
U24. The first exponential characterizes U24 together with a positive
atom of the energy measure at its lower endpoint.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared
open Real RadialEnergy

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {R : ℝ → ℝ} {c δ α B : ℝ} {k J : ℕ}

theorem wide_positive (h : M.wideTest i) : 0 < M.energyRate := by
  obtain ⟨k,p,ε,e,u⟩ := h
  have v := e.trans_le (M.score_budget i p u)
  refine M.energyRate_nonneg.lt_of_ne fun r => ?_
  rw [← r] at v
  norm_num at v

theorem full_reference :
    M.referenceTest i (Energy.energyReading M) ↔
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x := by
  rw [M.reference_iff i (Energy.full_scale M),M.wide_iff i]
  exact ⟨And.left,fun h => ⟨h,amplitude_pos (M.wide_positive i h)⟩⟩

theorem atom_reference :
    M.referenceTest i (Energy.firstMass M) ↔
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ∧
      0 < Energy.masses M {M.energyRate} := by
  rw [M.reference_iff i (Energy.mass_scale M),M.wide_iff i,Energy.coefficient_pos M]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,M.wide_positive i h.1,h.2⟩⟩

theorem atom_budget (p : 0 < k)
    (h : ∃ᶠ x in lateBoxes, M.referenceBox i (Energy.firstMass M) k δ x) :
    δ ≤ 3024*(k:ℝ)^4*M.energyRate^4*MassProfile.profile M.energyRate 0*
        (Energy.masses M).real {M.energyRate} := by
  refine (M.reference_budget i (Energy.mass_scale M) p h).trans_eq ?_
  unfold Energy.coefficient
  ring

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.wide_positive
#print axioms WilsonPublicCheck.MatchedModel.full_reference
#print axioms WilsonPublicCheck.MatchedModel.atom_reference
#print axioms WilsonPublicCheck.MatchedModel.atom_budget
