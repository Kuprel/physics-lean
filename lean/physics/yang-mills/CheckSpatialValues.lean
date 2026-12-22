import CheckSpatial
import CheckDoublingValues

/-!
# Spatially displaced Wilson increments at double distance

The detector may be displaced by an arbitrary spatial lattice
translation chosen after seeing the cutoff and the volume. Slide
half the time displacement onto the detector before applying
reflection positivity.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem response_max :
    ∀ᶠ b in latticeLimit, ∀ n, n ≤ M.room b →
      M.response b n ⟨0,rfl⟩ = M.reading b n ∧
        ∀ z, |M.response b n z| ≤ M.reading b n := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future] with b a
  intro n e
  exact ⟨Spatial.middle_zero M.data.lattice M.probe_future 1 M.data.periods b
    M.data.trajectory n a e,fun z =>
    Spatial.middle M.data.lattice M.probe_future 1 M.data.periods b M.data.trajectory z n a e⟩

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.response_max
