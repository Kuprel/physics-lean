import math.PairOmissions
import math.PairCalibration
import math.BinaryObservations

namespace Theory.PairOmissions
noncomputable section
open Set StateCount CompleteReadouts QuantumTheory ThreeDimensions SwapCnot
open Turns ModelOperations

variable {F : ℕ → StateCount.System} (O : Family F)

section Axes
local notation "p" => pole 2
open Laboratory Reconstruction BitCoords PairTables TwoBits PairFromModel
open scoped Matrix.Norms.Elementwise

variable {T : Tomography F} {L : Labs T} (D : Dynamics L)
    (X : Complete (observed D 2) 2)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (cal : UnitOnBase (L.tests 2).weight C)
    (M : PairFaceIsBit C (Laboratory.pair L)) (measured : homog C M.test = X.p 0)
    (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (ball : K '' S = unitBall 2)
    (pole_eq : K M.poleState = p)

include cal measured ball pole_eq in
theorem axes (i : Fin 2) : homog C (ruleOf K (yes (axis i))) = X.p i := by
  have first := ruleOf_yes_pole K ball M.pure.1 pole_eq M.test M.valid M.yes M.no
  fin_cases i
  · exact (congrArg (homog C) first).trans measured
  · have opp : yes (-p) = sure - yes p := by apply Prod.ext <;> norm_num [yes,sure]
    change homog C (ruleOf K (yes (-p))) = X.p 1
    rw [opp,map_sub,ruleOf_sure,first,map_sub,measured]
    apply LinearMap.ext_on (WeightedReachability.base_spans (L.tests 2).weight)
    intro x hx
    rw [LinearMap.sub_apply,homog_unit C _ (CalibratedPair.unit D C cal hx)]
    have h := X.total x hx
    rw [Fin.sum_univ_two] at h
    change 1 - X.p 0 x = _
    linarith

end Axes
end
end Theory.PairOmissions
