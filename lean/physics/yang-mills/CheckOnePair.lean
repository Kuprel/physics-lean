import CheckSingleScale

/-!
# A single pair of Wilson wall predictors

Use one spatial displacement and allow the excess over half the score
to shrink with time. For unit physical displacement a fixed positive
multiple of the inverse square root of time suffices.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace SideMirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n d : ℕ} {c α : ℝ}

def rawPairTrial (a : i ∈ side timeAxis) (c : ℝ) (n d : ℕ) (b : ℕ × ℕ) : Prop :=
  let C := M.run.family
  let m := M.data.periods b.1
  let N := b.2
  let f := M.singleInsertion b n
  let z := M.gridStep b a d
  Fits C.haar (C.beta N m) (Equiv.swap timeAxis i) (half C N m)
    (f - moved f z) (moved f (twiceOffset z) - moved f z) (2*M.rawReading b n i d) c

def OnePair (α : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ i, ∃ a : i ∈ side timeAxis, ∃ d : ℕ, 0 < d ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ α*((d:ℝ)^2/stamp n) ≤ c^2 ∧
      ∃ᶠ b in latticeLimit, M.rawPairTrial a c n d b

theorem unit_pair (a : i ∈ side timeAxis) (p : 0 < c)
    (h : ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
      M.rawPairTrial a (c/Real.sqrt (stamp n)) n 1 b) :
    M.OnePair (c^2) := by
  refine (h.and_eventually (stamp_limit.eventually (eventually_ge_atTop (c^2)))).mono ?_
  rintro n ⟨v,u⟩
  have t := stamp_pos n
  have j := Real.sqrt_pos.mpr t
  refine ⟨i,a,1,by decide,_,div_pos p j,(div_le_one j).mpr ?_,?_,v⟩
  · exact (Real.le_sqrt p.le t.le).mpr u
  rw [div_pow,Real.sq_sqrt t.le,Nat.cast_one,one_pow,← mul_div_assoc,mul_one]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.unit_pair
