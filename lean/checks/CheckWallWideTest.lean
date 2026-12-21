import checks.CheckWallQuadraticBudget

/-!
# A test with no parity and no conditional expectation

Use three ordinary overlaps with the same insertion and the same
detector cost. A positive comparison with the continuum excess gives
an explicit exclusion interval in the original spectrum.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences


open UnsolvedTargets UnsolvedTargets.Infrared

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

theorem excess_gap {k : ℕ} {δ : ℝ} (p : 0 < k) (d : 0 < δ)
    (h : ∃ᶠ x in lateBoxes, M.excessTest i k δ x) :
    let α := Real.sqrt (5*δ/(1008*(k:ℝ)^4))
    0 < α/8000000 ∧ Disjoint M.spectrum (Ioo 0 (α/8000000)) := by
  intro α
  have a : 0 < α := by unfold α; positivity
  refine ⟨by positivity,M.data.energy_gap a ((M.fast_iff a).mpr ?_)⟩
  refine (Real.sqrt_le_iff.mpr ⟨M.energyRate_nonneg,?_⟩)
  rw [div_le_iff₀ (by positivity)]
  linarith only [M.score_budget i p h]

end MatchedModel

def OrdinaryLocalization :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, M.wideTest i

theorem ordinary_iff : WilsonLocalization ↔ OrdinaryLocalization := by
  constructor
  · intro a G
    obtain ⟨M,i,h⟩ := a G
    exact ⟨M,i,(M.wide_iff i).mp h⟩
  intro a G
  obtain ⟨M,i,h⟩ := a G
  exact ⟨M,i,(M.wide_iff i).mpr h⟩

theorem matched_of_ordinary (h : OrdinaryLocalization) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,k,p,δ,d,z⟩ := h G
  exact ⟨M,_,M.excess_gap i p d z⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.excess_gap
#print axioms WilsonPublicCheck.OrdinaryLocalization
#print axioms WilsonPublicCheck.ordinary_iff
#print axioms WilsonPublicCheck.matched_of_ordinary
