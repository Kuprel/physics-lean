import CheckWallResponse
import CheckPlaneSteps

/-!
# A one-plane test for the Wilson energy rate

Compare the squared response of a detector to the distant energy
increment with the detector's own correlation at a fixed short lag.
The lag is in physical units. Both measurements use the original law.
A strictly positive margin relative to the detector norm must survive
at arbitrarily large separations. The detector itself can vary freely.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace WallLag

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- The detector may extend into the positive half if it still fits
there after translation. In the one-plane application it lies at zero. -/
def Trial (L s : ℕ) (f a : C(Configuration g l,ℂ)) (u : ℝ) : Prop :=
  InSlab (2*L) a ∧ InSlab (2*L) (later s a) ∧
  rp ν β f f * (rp ν β (later s a) (later s a) + u * rp ν β a a) <
    (rp ν β a f)^2

/-- In the plane test all three terms involving the detector are ordinary
correlations. No conditional means or reflected observables are needed. -/
def Plane (s : ℕ) (f : C(Configuration g l,ℂ)) (V u : ℝ) : Prop :=
  ∃ a, InSlab 0 a ∧ V*(planeCross ν β a a (2*s) + u*planeCross ν β a a 0) <
    (planeCross ν β a f 0)^2

end WallLag

namespace MatchedModel
open Real WallLag
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def lagTrial (j : ℕ) (u : ℝ) (x : ℕ × ℕ × ℕ) : Prop :=
  let C := M.run.family
  let N := x.2.2
  let m := M.data.periods x.2.1
  let f := insertionDelta M.data.lattice N m 1 x.1 M.probe
  ∃ a, Trial C.haar (C.beta N m) (extent C N m) (blocks C N j) f a u

end MatchedModel

end
end WilsonPublicCheck
