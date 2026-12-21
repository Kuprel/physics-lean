import checks.CheckWallSeedTrial
import checks.CheckWallWideTest

/-!
# Applying the row construction with a fixed offset

The overlap test uses only four ordinary energy correlations
of the same observable. Its normalization uses a sum of ordinary
correlations of that observable with its translates.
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

def seedBox (k J : ℕ) (δ : ℝ) (x : Box) : Prop := by
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let w := prescribed k x.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let z := M.gridStep b i.property 1
  let σ := Equiv.swap timeAxis i.val
  exact ∃ y a, Reads (patch σ y (w*R) T) a ∧
    seedTrial C.haar (C.beta b.2 m) z (2*w) (J*(2*w)) (δ*M.excess (stamp x.1))
      (M.singleInsertion b x.1) (a.comp (frame σ G.val y))

theorem seed_cases (p : 0 < k) (e : 0 < ε) (x : Box) (s : M.excessTest i k ε x) :
    M.seedBox i k 2 (ε/4) x ∨ M.seedBox i k 3 (ε/4) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨y,a,u,q⟩ := s
  obtain ⟨J,d,t,r,g⟩ := seed_extract _ _ _ _ y (even_period M.data.trajectory _ _)
    (M.unit_grid _ i.property) u (WallScale.positive p (stamp_pos x.1))
    (mul_pos e (M.excess_pos (stamp_pos x.1))) q
  rw [show ε*M.excess (stamp x.1)/4 = ε/4*M.excess (stamp x.1) by ring] at g
  rcases d with rfl|rfl
  · exact Or.inl ⟨t,a,r,g⟩
  exact Or.inr ⟨t,a,r,g⟩

theorem seed_adjacent (p : 0 < k) {J : ℕ} (j : 2 ≤ J) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in lateBoxes, M.seedBox i k J ε x → M.adjacent i (J*k) δ x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let B := 28/3*(k:ℝ)^2*M.energyRate + 1
  have m := M.energyRate_nonneg
  have b : 0 < B := by unfold B; positivity
  let δ := ε/B
  have d : 0 < δ := div_pos e b
  refine ⟨δ,d,?_⟩
  have t := (M.normalized_limit i k).eventually
    (gt_mem_nhds (show 28/3*(k:ℝ)^2*M.energyRate < B by unfold B; linarith))
  filter_upwards [M.room_at (J*k) 2,t] with x room q
  rintro ⟨y,a,u,l₀⟩
  let C := M.run.family
  let A := M.data.periods x.2.1
  let R := (C.denominator x.2.2).val
  let w := prescribed (J*k) x.1
  let L := 2*prescribed k x.1
  have ht := even_period M.data.trajectory x.2.2 A
  have sm : 2*(w*R) < (C.period A * C.denominator x.2.2).val := by
    change 2*(w*R) ≤ half C x.2.2 A at room
    change (C.period A * C.denominator x.2.2).val = 2*half C x.2.2 A at ht
    have hp := (C.period A * C.denominator x.2.2).property
    have hp' : 0 < 2*half C x.2.2 A := lt_of_lt_of_eq hp ht
    rw [ht]
    exact lt_of_le_of_lt room (by omega)
  have f : w = J*prescribed k x.1 := Nat.mul_assoc _ _ _
  have kl : 0 < L := Nat.mul_pos (by decide) (WallScale.positive p (stamp_pos _))
  have lw : L ≤ w := by rw [f]; exact Nat.mul_le_mul_right _ j
  rw [show J*(2*prescribed k x.1) = 2*w by rw [f]; ring] at l₀
  obtain ⟨s,z⟩ := (patch_mem _ _).mp u
  rw [← Nat.mul_assoc] at s
  obtain ⟨c,r,h⟩ := seed_build _ _ _ _ y ht (M.unit_grid _ i.property) s z lw kl sm l₀
  have v := (div_lt_iff₀ (M.excess_pos (stamp_pos x.1))).mp q
  have a₁ := mul_le_mul_of_nonneg_left v.le d.le
  rw [← mul_assoc δ B,show δ*B=ε from div_mul_cancel₀ _ b.ne',mul_left_comm δ] at a₁
  refine ⟨y,c,r,?_⟩
  exact le_of_mul_le_mul_left (a₁.trans h) (show 0 < (L:ℝ)^2 by positivity)

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.seedBox
#print axioms WilsonPublicCheck.MatchedModel.seed_cases
#print axioms WilsonPublicCheck.MatchedModel.seed_adjacent
