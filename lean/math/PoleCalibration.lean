import math.PairOmissions
import math.PairProbes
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

include cal measured ball pole_eq in
/-- Every cell of the calibrated four-outcome readout has exactly the
joint spin weight divided by four, including for correlated inputs. -/
theorem cells (J : Coupling X X (observed D 4)) (agree : PairRecords.Matches D X J)
    (Q : Complete (observed D 4) 4)
    (hq : ∀ i (z : (observed D 4).states), Q.p i z.val =
      J.E.both z ((@finProdFinEquiv 2 2).symm i).1 ((@finProdFinEquiv 2 2).symm i).2) :
    (observed D 4).states = normalized C (Laboratory.pair L) ∧
    ∀ (i : Fin 4) (j k : Fin 2), (@finProdFinEquiv 2 2).symm i = (j,k) →
      ∀ z ∈ (observed D 4).states,
        Q.p i z = weight (pairTriple C (Laboratory.pair L) K z) (axis j) (axis k) / 4 := by
  have total := CalibratedPair.total D X J C cal (PairRecords.products D X J agree)
  have unit (x) (hx : x ∈ (observed D 4).states) :
      PairTables.total C (Laboratory.pair L) x = 1 := by rw [← total]; exact hx.2
  have base : (observed D 4).states = normalized C (Laboratory.pair L) := by
    change {x ∈ (F 4).cone | (L.tests 4).total x = 1} = _
    rw [total]
    rfl
  refine ⟨base,?_⟩
  intro i j k h z hz
  have eq := hq i ⟨z,hz⟩
  rw [h,PairRecords.everywhere D X J agree] at eq
  have odds_eq := odds_pairTriple C (Laboratory.pair L) K (unit z hz)
    (yes (axis j)) (yes (axis k))
  rw [odds_yes,pairOdds_apply,axes D X C cal M measured K ball pole_eq,
    axes D X C cal M measured K ball pole_eq] at odds_eq
  exact eq.trans odds_eq.symm

end Axes
end
end Theory.PairOmissions
