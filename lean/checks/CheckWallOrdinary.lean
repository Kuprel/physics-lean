import checks.CheckWallWideWitness
import checks.CheckWallCurvature

/-!
# Single insertions in a matched model

The detector may be any continuous wall observable in the
prescribed patch. The three translated copies are evaluated
with the original Wilson law in this box.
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
open WallDifferences

open SideMirror UnsolvedTargets UnsolvedTargets.Infrared
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {k N : ℕ} {ε : ℝ}

def ordinary (k : ℕ) (x : Box) (threshold : ℝ) : Prop := by
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let w := prescribed k x.1
  let L := w * (C.denominator b.2).val
  let T := half C b.2 m
  let f := M.singleInsertion b x.1
  let z := M.gridStep b i.property 1
  let σ := Equiv.swap timeAxis i.val
  exact ∃ y a, Reads (patch σ y L T) a ∧
    threshold ≤ wideScore C.haar (C.beta b.2 m) z (2*w) f (a.comp (frame σ G.val y))

def ordinaryFraction (k : ℕ) (ε : ℝ) (x : Box) : Prop :=
  M.ordinary i k x (((2*prescribed k x.1:ℕ):ℝ)^2*(ε*(2*M.unitLoss i.val x)))

theorem ordinary_mono {x : Box} {u v : ℝ} (s : u ≤ v)
    (a : M.ordinary i k x v) : M.ordinary i k x u := by
  obtain ⟨y,g,p,q⟩ := a
  exact ⟨y,g,p,s.trans q⟩

theorem ordinary_adjacent (p : 0 < k) (x : Box) (a : M.ordinaryFraction i k ε x) :
    M.adjacent i k ε x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨y,g,u,q⟩ := a
  exact wide_to_contrast _ _ _ _ y (even_period M.data.trajectory _ _) (M.unit_grid _ i.property)
    u (WallScale.positive p (stamp_pos _)) q

theorem adjacent_ordinary (p : 0 < k) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in lateBoxes, M.adjacent i k ε x → M.ordinaryFraction i k δ x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨N,n,v⟩ := M.wide_budget i k e
  refine ⟨WallDifferences.scale N N ^ 2*ε,
    mul_pos (sq_pos_of_pos (scale_pos n n)) e,?_⟩
  have vis : ∀ᶠ x in lateBoxes, InSlab
      (half M.run.family x.2.2 (M.data.periods x.2.1)) (M.singleInsertion x.2 x.1) := by
    refine eventually_curry_iff.mpr (Eventually.of_forall fun j => ?_)
    filter_upwards [M.single_visible j] with b a
    exact fun U V h => a U V (h.mono subset_union_left)
  filter_upwards [v,vis,M.unitLoss_pos i.property] with x z b a
  rintro ⟨y,g,u,q⟩
  have h := M.gradient_units i x
  dsimp only at h
  have t := z.1
  have s := z.2
  have d := contrast_to_wide M.run.family.haar
    (M.run.family.beta x.2.2 (M.data.periods x.2.1)) _ _ y
    (even_period M.data.trajectory _ _) (M.unit_grid _ i.property) u b
    (WallScale.positive p (stamp_pos _)) n n
    (show 0 < ε*(2*M.unitLoss i.val x) by positivity)
    ((congrArg (fun y => 256*y) h.1).le.trans t)
    ((congrArg (fun y => 16*((2*prescribed k x.1:ℕ):ℝ)^2*y) h.2).le.trans s) q
  unfold ordinaryFraction
  rw [mul_assoc (WallDifferences.scale N N ^ 2)]
  exact d

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.ordinary
#print axioms WilsonPublicCheck.MatchedModel.ordinaryFraction
#print axioms WilsonPublicCheck.MatchedModel.ordinary_mono
#print axioms WilsonPublicCheck.MatchedModel.ordinary_adjacent
#print axioms WilsonPublicCheck.MatchedModel.adjacent_ordinary
