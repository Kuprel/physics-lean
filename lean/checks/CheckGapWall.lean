import checks.CheckGapTransfer
import checks.CheckWallArrayGap
import checks.CheckWallFraction
import checks.CheckWallWideTest

/-!
# Physical spectral intervals for the wall observables

The same selected Hamiltonian is used throughout. Each estimate
depends only on the specified positive detector lower bound.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
open Wilson WilsonResampling WilsonPairing Mirror
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared WallBessel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

variable (i : SpaceAxis) {D ε δ α B : ℝ} {k J : ℕ}

theorem below_half {b : ℝ} (p : 0 < b) (l : b ≤ M.energyRate) :
    0 < b/2 ∧ Disjoint M.spectrum (Ioo 0 (b/2)) :=
  ⟨half_pos p,(Motion.gap_iff M).mpr (by linarith only [l,Charge.energy_threshold M])⟩

theorem wall_interval (d : 0 < D) (e : 0 < ε)
    (h : ∃ᶠ x in late, (M.wallTable i).captures D ε x) :
    0 < 5*penalty ε/(54*D) ∧ Disjoint M.spectrum (Ioo 0 (5*penalty ε/(54*D))) := by
  obtain ⟨a,b⟩ := M.fraction_rate i d e h
  have j := (sq_nonneg _).trans_lt a
  rw [show 5*penalty ε/(54*D) = 5*penalty ε/(27*D)/2 by ring]
  exact M.below_half (by positivity) b

theorem excess_interval (p : 0 < k) (d : 0 < δ)
    (h : ∃ᶠ x in lateBoxes, M.excessTest i k δ x) :
    let r := Real.sqrt (5*δ/(1008*(k:ℝ)^4))
    0 < r/2 ∧ Disjoint M.spectrum (Ioo 0 (r/2)) := by
  intro r
  refine M.below_half (by unfold r; positivity) ?_
  refine Real.sqrt_le_iff.mpr ⟨M.energyRate_nonneg,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [M.score_budget i p h]

theorem seed_interval (p : 0 < k) (j : 0 < J) (d : 0 < δ)
    (h : ∃ᶠ x in lateBoxes, M.seedBox i k J δ x) :
    let r := Real.sqrt (5*δ/(1008*(J:ℝ)^2*(k:ℝ)^4))
    0 < r/2 ∧ Disjoint M.spectrum (Ioo 0 (r/2)) := by
  intro r
  refine M.below_half (by unfold r; positivity) ?_
  refine Real.sqrt_le_iff.mpr ⟨M.energyRate_nonneg,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [M.seed_budget i p j h]

theorem array_interval (p : 0 < k) (j : 0 < J) (a : 0 < α) (b : 0 < B)
    (h : ∃ᶠ x in lateBoxes, M.arrayBox i k J α B x) :
    let r := Real.sqrt (5*α^2/(1008*B*(J:ℝ)^2*(k:ℝ)^4))
    0 < r/2 ∧ Disjoint M.spectrum (Ioo 0 (r/2)) := by
  rw [show 5*α^2/(1008*B*(J:ℝ)^2*(k:ℝ)^4) =
    5*(α^2/B)/(1008*(J:ℝ)^2*(k:ℝ)^4) by ring]
  exact M.seed_interval i p j (by positivity) (h.mono fun _ v => M.array_to_seed i p a b v)

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.below_half
#print axioms WilsonPublicCheck.MatchedModel.wall_interval
#print axioms WilsonPublicCheck.MatchedModel.excess_interval
#print axioms WilsonPublicCheck.MatchedModel.seed_interval
#print axioms WilsonPublicCheck.MatchedModel.array_interval
