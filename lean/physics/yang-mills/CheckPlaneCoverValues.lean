import CheckPlaneCover
import CheckFarPredictionValues

/-!
# Covers of the Wilson conditional mean

Regard the two boundary planes as independent arguments of a continuous
kernel. Compactness supplies finite-rank fits to arbitrary accuracy on
each fixed lattice. A quantitative cover estimate is needed to keep
their square budgets small as the lattice grows.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem cover_obstruction (g : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {δ : ℝ} (p : 0 < δ) (h : ∃ᶠ x in lateBoxes, δ ≤ M.nearPart x) :
    ∃ᶠ i in atTop, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ b in latticeLimit,
      ¬SectionCover (M.farKernel b i) (M.availableSteps b) ε := by
  apply (M.fit_obstruction g p h).mono
  rintro i ⟨ε,u,v⟩
  exact ⟨ε,u,(v.and_eventually (M.cover_implies_fit i)).mono fun _ a c => a.1 (a.2 ε u c)⟩

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.cover_obstruction
