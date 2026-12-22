import CheckWallArray
import CheckWallLagValues

/-!
# Combining a spatial family of Wilson plane detectors

The response vector supplies the coefficients of a single detector. An
absolute row sum for the lagged Gram matrix, with a positive multiple of
the equal-time Gram matrix added before taking absolute values, controls
the cost. There is no factor counting the number of detectors.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open Real WallLag
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Only a single plane observable and its spatial translates are used.
Both the spatial grid and the observable may vary with the box. -/
def spatialArray (j : ℕ) (u : ℝ) (x : ℕ × ℕ × ℕ) : Prop :=
  let C := M.run.family
  let N := x.2.2
  let m := M.data.periods x.2.1
  let l := C.period m * C.denominator N
  let β := C.beta N m
  let f := insertionDelta M.data.lattice N m 1 x.1 M.probe
  ∃ H : AddSubgroup (Site l), (∀ z : H, z.val timeAxis = 0) ∧
    ∃ a, InSlab 0 a ∧ M.signal x * rowCost C.haar β H (blocks C N j) u a <
      responseSum C.haar β H a f

theorem plane_of_spatialArray {j : ℕ} {u : ℝ} {x : ℕ × ℕ × ℕ}
    (a : M.spatialArray j u x) : M.planeTrial j u x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨H,d,y,v,b⟩ := a
  exact plane_of_translates M.run.family.haar _ H (extent_eq M.data.trajectory _ _) d
    v (M.nonnegative x.2 x.1) b

theorem array_rate {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : 0 < j)
    (h : ∃ᶠ x in lateBoxes, M.spatialArray j u x) :
    0 < -log (1-u)/(2*j) ∧ -log (1-u)/(2*j) ≤ M.energyRate :=
  M.plane_rate hu hj (h.mono fun _ b => M.plane_of_spatialArray b)

/-- Uniform over spatial subgroups, the plane observable, and the number
of its translates. The loss parameter u can be arbitrarily small. -/
theorem no_gap_arrays (n : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    (j : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x in lateBoxes, ¬M.spatialArray j u x :=
  (M.no_gap_planes n j hu).mono fun _ a b => a (M.plane_of_spatialArray b)

end MatchedModel

theorem matched_of_spatial_array
    (h : ∀ G, ∃ M : MatchedModel G, ∃ (j : ℕ) (u : ℝ), 0 < j ∧ 0 < u ∧
      ∃ᶠ x in MatchedModel.lateBoxes, M.spatialArray j u x) : MatchedGap := by
  apply matched_of_plane_lag
  intro G
  obtain ⟨M,j,u,a,b,t⟩ := h G
  exact ⟨M,j,u,a,b,t.mono fun _ w => M.plane_of_spatialArray w⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.array_rate
#print axioms WilsonPublicCheck.MatchedModel.no_gap_arrays
#print axioms WilsonPublicCheck.matched_of_spatial_array
