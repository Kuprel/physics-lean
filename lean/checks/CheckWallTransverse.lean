import checks.CheckWallArrayBuild

/-!
# A sufficient lower bound per observable

Use L squared observables in the common patch, then L longitudinal
copies of each. Uniform control of the row sums permits individual
responses on the order of the square root of Y divided by L cubed.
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

variable {J : ℕ} {α B : ℝ}

def arrayBox (k J : ℕ) (α B : ℝ) (x : Box) : Prop := by
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let w := prescribed k x.1
  let L := 2*w
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let z := M.gridStep b i.property 1
  let σ := Equiv.swap timeAxis i.val
  let l := C.period m * C.denominator b.2
  let β := C.beta b.2 m
  exact ∃ y : Site l, ∃ D : Fin (L^2) → C(Configuration G.val l,ℂ),
    (∀ j, Reads (patch σ y (w*R) T) (D j)) ∧
    arrayBound C.haar β z (fun j => (D j).comp (frame σ G.val y)) L B ∧
    ∀ j, α*Real.sqrt (M.excess (stamp x.1)/(L:ℝ)^3) ≤
      cross (sample C.haar β z (M.singleInsertion b x.1)
        ((D j).comp (frame σ G.val y))) L (J*L) 0

theorem array_to_seed (p : 0 < k) (a : 0 < α) (b : 0 < B)
    {x : Box} (h : M.arrayBox i k J α B x) : M.seedBox i k J (α^2/B) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨y,D,u,v,c⟩ := h
  exact ⟨y,transverse_seed _ _ _ (even_period M.data.trajectory _ _) _ y D u v
    (Nat.mul_pos (by decide) (WallScale.positive p (stamp_pos _))) b a
    (M.excess_pos (stamp_pos x.1)) c⟩

theorem array_captures (p : 0 < k) (j : 2 ≤ J) (a : 0 < α) (b : 0 < B)
    (h : ∃ᶠ x in lateBoxes, M.arrayBox i k J α B x) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x :=
  M.seed_captures i p j (div_pos (sq_pos_of_pos a) b)
    (h.mono fun _ t => M.array_to_seed i p a b t)

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.arrayBox
#print axioms WilsonPublicCheck.MatchedModel.array_to_seed
#print axioms WilsonPublicCheck.MatchedModel.array_captures
