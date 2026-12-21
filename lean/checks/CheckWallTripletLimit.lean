import checks.CheckWallThreeShifts
import math.WallExclusion
import checks.CheckSlabCeiling

/-!
# An explicit ceiling from three separations

Test the odd detector at one displacement covering the whole slab
and two further equally spaced displacements. The spacing can be
much smaller than the slab width.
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
open SideMirror UnsolvedTargets.Infrared SlabDifference SlabReflection
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

open WallGradient
variable {D η r s h ε : ℝ}

theorem violates_triple (d : 0 < D) (m : 0 < M.energyRate)
    (p : 0 < s) (q : 0 < h) (v : Real.sqrt (D*M.energyRate) ≤ s)
    (a : 0 < η) (c : η ≤ 1) (b : 0 ≤ r) (e : 4*(r+1)^2*η < WallGradient.test s h r) :
    ∀ᶠ x in late, ¬ (M.wallTable i).captures D (1-η^2) x := by
  let j := walk stamp M.energyRate s
  let k := walk stamp M.energyRate h
  have u : Length stamp M.energyRate j s := walk_length stamp_limit p.le
  have f : Length stamp M.energyRate k h := walk_length stamp_limit q.le
  have g := WallGradient.ceiling r (M.gradient_profile i m p u)
    (M.gradient_profile i m (by positivity) (u.sum f))
    (M.gradient_profile i m (by positivity) (u.sum (f.sum f))) e
  have t := M.triple_capture i (steps stamp M.energyRate s) k (M.wider_steps d m v) a c b
  change ∀ᶠ x in lateBoxes, _
  filter_upwards [g,t] with x l y
  intro w
  exact (not_lt_of_ge (y ((M.wall_exact i _ _ x).mp w).2)) l

theorem triple_necessary (d : 0 < D) (m : 0 < M.energyRate)
    (p : 0 < s) (q : 0 < h) (v : Real.sqrt (D*M.energyRate) ≤ s)
    (a : 0 < η) (c : η ≤ 1) (b : 0 ≤ r)
    (w : ∃ᶠ x in late, (M.wallTable i).captures D (1-η^2) x) :
    WallGradient.test s h r ≤ 4*(r+1)^2*η :=
  le_of_not_gt fun e => w (M.violates_triple i d m p q v a c b e)

def checkDistance (D : ℝ) := max 4 (Real.sqrt (D*M.energyRate))

theorem explicit_ceiling (d : 0 < D) :
    ∀ᶠ x in late, ¬ (M.wallTable i).captures D (WallGradient.allowance (M.checkDistance D)) x := by
  have p : 4 ≤ M.checkDistance D := le_max_left _ _
  have q : 0 < M.checkDistance D := by linarith
  rcases M.energyRate_nonneg.eq_or_lt with h|h
  · exact M.no_capture_zero i d (allowance_range p).1 h.symm
  exact M.violates_triple i d h q (one_div_pos.mpr q) (le_max_right _ _)
    (missed_pos p) (missed_small p).le (weight_small p).1.le (excludes p)

theorem explicit_fraction (d : 0 < D)
    (w : ∃ᶠ x in late, (M.wallTable i).captures D ε x) :
    let s := M.checkDistance D
    ε < 1-s^8/6250000*Real.exp (-((s+2/s)^2)) := by
  dsimp only
  rw [← exact_allowance]
  obtain ⟨x,⟨p,k,a,t,l,b,v⟩,g⟩ := (w.and_eventually (M.explicit_ceiling i d)).exists
  exact lt_of_not_ge fun e => g ⟨p,k,a,t,l,b,(mul_le_mul_of_nonneg_right e p.le).trans v⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.violates_triple
#print axioms WilsonPublicCheck.MatchedModel.triple_necessary
#print axioms WilsonPublicCheck.MatchedModel.checkDistance
#print axioms WilsonPublicCheck.MatchedModel.explicit_ceiling
#print axioms WilsonPublicCheck.MatchedModel.explicit_fraction
