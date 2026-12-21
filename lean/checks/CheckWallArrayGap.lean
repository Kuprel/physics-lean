import checks.CheckWallSeedLimit
import checks.CheckWallTransverse

/-!
# The spectrum constrained by an array

The exclusion interval is linear in the individual signal
coefficient and inversely proportional to the square root of
the bound on the correlation sums.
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

theorem seed_ceiling (p : 0 < k) (j : 0 < J) :
    ∀ᶠ x in lateBoxes, M.seedBox i k J ε x →
      ε*M.excess (stamp x.1) ≤ (J:ℝ)^2*
        (((2*prescribed k x.1:ℕ):ℝ)^4*(2*M.unitBend i.val x)) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  refine eventually_curry_iff.mpr (Eventually.of_forall fun n => ?_)
  filter_upwards [M.single_visible n] with b z
  rintro ⟨y,g,u,q⟩
  have s : InSlab (half M.run.family b.2 (M.data.periods b.1)) (M.singleInsertion b n) :=
    fun U V e => z U V (e.mono subset_union_left)
  have w := Nat.mul_pos (show 0 < 2 by decide) (WallScale.positive p (stamp_pos n))
  have e := seed_limit _ _ _ (even_period M.data.trajectory b.2 _) s
    ((patch_mem _ y).mp u).2 (Nat.mul_pos j w) w q
  have v := (M.gradient_units i (n,b)).2
  rw [v,Nat.cast_mul J] at e
  refine e.trans_eq ?_
  simp only [prescribed]
  ring

theorem seed_budget (p : 0 < k) (j : 0 < J)
    (h : ∃ᶠ x in lateBoxes, M.seedBox i k J ε x) :
    ε ≤ (J:ℝ)^2*(1008/5*(k:ℝ)^4*M.energyRate^2) := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    ((M.quadratic_limit i k).const_mul ((J:ℝ)^2))
  refine (h.and_eventually (M.seed_ceiling i (ε:=ε) p j)).mono ?_
  intro x s
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (M.excess_pos (stamp_pos x.1))).mpr (s.2 s.1)

theorem transverse_gap (p : 0 < k) (j : 0 < J) (a : 0 < α) (b : 0 < B)
    (h : ∃ᶠ x in lateBoxes, M.arrayBox i k J α B x) :
    let r := Real.sqrt (5*α^2/(1008*B*(J:ℝ)^2*(k:ℝ)^4))
    0 < r/8000000 ∧ Disjoint M.spectrum (Ioo 0 (r/8000000)) := by
  intro r
  have d := M.seed_budget i p j (h.mono fun _ t => M.array_to_seed i p a b t)
  rw [div_le_iff₀ b] at d
  have c : 0 < r := by unfold r; positivity
  refine ⟨by positivity,M.data.energy_gap c ((M.fast_iff c).mpr ?_)⟩
  refine Real.sqrt_le_iff.mpr ⟨M.energyRate_nonneg,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [d]

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.seed_ceiling
#print axioms WilsonPublicCheck.MatchedModel.seed_budget
#print axioms WilsonPublicCheck.MatchedModel.transverse_gap
