import CheckSectorTest
import math.WilsonRemainderRate

/-!
# Recovering the energy rate from one time and three spatial positions

The normalized difference between four times the spatial loss and
the loss at double the displacement has limit 27m/5. Each box uses
only the readings at zero, one and two spatial steps.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WilsonInvariant WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {s : ℕ → ℝ} {c α : ℝ}

def boxDefect (i : Axis) (s : ℕ → ℝ) (x : ℕ × ℕ × ℕ) :=
  let L := M.rawReading x.2 x.1 i
  stamp x.1 * (4*L (s x.1) - L (2*s x.1)) / (s x.1 ^ 2 * L (s x.1))

def unitLoss (i : Axis) (x : ℕ × ℕ × ℕ) := M.rawReading x.2 x.1 i 1
def unitBend (i : Axis) (x : ℕ × ℕ × ℕ) :=
  4*M.unitLoss i x - M.rawReading x.2 x.1 i 2

def ThreeReadings (i : Axis) (α : ℝ) : Prop :=
  ∃ᶠ x in lateBoxes, α*M.unitLoss i x ≤ stamp x.1*M.unitBend i x

end MatchedModel

end
end WilsonPublicCheck
