import checks.CheckWallWideTest
import checks.CheckEnergyScale

/-!
# Changing the reference size of the ordinary wall test

The optimal overlap is compared to a function of time fixed before
choosing the period or the cutoff. A vanishing leading coefficient
rules out the stronger test.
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
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared
open Real RadialEnergy

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {R : ℝ → ℝ} {c δ α B : ℝ} {k J : ℕ}

theorem size_pos (h : Energy.Scale M R c) (n : ℕ) :
    0 < Energy.size R (stamp n) := by
  have e := h.pos (stamp n) (by unfold stamp; linarith)
  have p := stamp_pos n
  unfold Energy.size
  positivity

theorem reference_limit (h : Energy.Scale M R c) :
    Tendsto (fun x : Box => M.excess (stamp x.1) / Energy.size R (stamp x.1))
      lateBoxes (𝓝 c) := by
  have d : Tendsto (Prod.fst : Box → ℕ) lateBoxes atTop :=
    tendsto_atTop.2 fun a => eventually_curry_iff.mpr
      ((eventually_ge_atTop a).mono fun _ e => Eventually.of_forall fun _ => e)
  exact h.lim.comp (stamp_limit.comp d)

def referenceBox (R : ℝ → ℝ) (k : ℕ) (δ : ℝ) (x : Box) :=
  M.ordinary i k x (δ*Energy.size R (stamp x.1))

def referenceTest (R : ℝ → ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in lateBoxes, M.referenceBox i R k δ x

theorem reference_budget (h : Energy.Scale M R c) (p : 0 < k)
    (a : ∃ᶠ x in lateBoxes, M.referenceBox i R k δ x) :
    δ ≤ 1008/5*(k:ℝ)^4*M.energyRate^2*c := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    ((M.quadratic_limit i k).mul (M.reference_limit h))
  refine (a.and_eventually (M.ordinary_ceiling i p)).mono fun x z => ?_
  rw [div_mul_div_cancel₀ (M.excess_pos (stamp_pos x.1)).ne']
  exact (le_div_iff₀ (M.size_pos h x.1)).mpr (z.2 _ z.1)

theorem reference_suffices (h : Energy.Scale M R c) (a : M.referenceTest i R) :
    M.wideTest i ∧ 0 < c := by
  obtain ⟨k,p,δ,d,v⟩ := a
  have u := pos_of_mul_pos_right (d.trans_le (M.reference_budget i h p v)) (by positivity)
  refine ⟨⟨k,p,δ/(c+1),by positivity,?_⟩,u⟩
  refine (v.and_eventually ((M.reference_limit h).eventually_le_const (lt_add_one c))).mono ?_
  rintro x ⟨a,b⟩
  apply M.ordinary_mono i _ a
  have q := (div_le_iff₀ (M.size_pos h x.1)).mp b
  calc
    _ ≤ δ/(c+1)*((c+1)*Energy.size R (stamp x.1)) := by gcongr
    _ = _ := by field_simp

theorem reference_iff (h : Energy.Scale M R c) :
    M.referenceTest i R ↔ M.wideTest i ∧ 0 < c := by
  refine ⟨M.reference_suffices i h,?_⟩
  rintro ⟨⟨k,p,δ,d,v⟩,q⟩
  refine ⟨k,p,δ*(c/2),by positivity,?_⟩
  have w := (M.reference_limit h).eventually_const_le (half_lt_self q)
  refine (v.and_eventually w).mono ?_
  rintro x ⟨a,b⟩
  apply M.ordinary_mono i _ a
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (M.size_pos h x.1)).mp b) d.le

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.size_pos
#print axioms WilsonPublicCheck.MatchedModel.reference_limit
#print axioms WilsonPublicCheck.MatchedModel.referenceBox
#print axioms WilsonPublicCheck.MatchedModel.referenceTest
#print axioms WilsonPublicCheck.MatchedModel.reference_budget
#print axioms WilsonPublicCheck.MatchedModel.reference_suffices
#print axioms WilsonPublicCheck.MatchedModel.reference_iff
