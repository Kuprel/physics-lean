import checks.CheckWallSeedSize

/-!
# The attainable single-detector response

For a threshold proportional to R(t)/t⁴, transfer to and from
the criterion using the original energy. All estimates hold in
the original order of limits.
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

theorem seed_mono {x : Box} (h : α ≤ δ) (a : M.seedBox i k J δ x) :
    M.seedBox i k J α x := by
  obtain ⟨y,g,w,B,b,u,v⟩ := a
  exact ⟨y,g,w,B,b,u,le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (M.excess_pos (stamp_pos x.1)).le) b.le) v⟩

theorem seed_scale_down (h : Energy.Scale M R c) (p : 0 < k)
    (a : ∃ᶠ x in lateBoxes, M.spectralSeed i R k J δ x)
    (l : α * (c/(2*(k:ℝ))) < δ) :
    ∃ᶠ x in lateBoxes, M.seedBox i k J α x := by
  refine (a.and_eventually (((M.row_limit h p).const_mul α).eventually_le_const l)).mono ?_
  rintro x ⟨u,v⟩
  apply M.seed_mono i _ ((M.row_box i p x).mp u)
  rw [le_div_iff₀ (M.excess_pos (stamp_pos x.1))]
  rw [← mul_div_assoc,div_le_iff₀ (M.row_pos h p x.1)] at v
  exact v

theorem seed_scale_up (h : Energy.Scale M R c) (p : 0 < k)
    (a : ∃ᶠ x in lateBoxes, M.seedBox i k J α x)
    (l : δ < α * (c/(2*(k:ℝ)))) :
    ∃ᶠ x in lateBoxes, M.spectralSeed i R k J δ x := by
  refine (a.and_eventually (((M.row_limit h p).const_mul α).eventually_const_le l)).mono ?_
  rintro x ⟨u,v⟩
  apply (M.row_box i p x).mpr
  apply M.seed_mono i _ u
  rw [div_le_iff₀ (M.excess_pos (stamp_pos x.1))]
  rw [← mul_div_assoc,le_div_iff₀ (M.row_pos h p x.1)] at v
  exact v

theorem spectral_budget (h : Energy.Scale M R c) (p : 0 < k) (j : 0 < J)
    (a : ∃ᶠ x in lateBoxes, M.spectralSeed i R k J δ x) :
    δ ≤ 504/5*(J:ℝ)^2*(k:ℝ)^3*M.energyRate^2*c := by
  let b := (J:ℝ)^2*(1008/5*(k:ℝ)^4*M.energyRate^2)
  rw [show 504/5*(J:ℝ)^2*(k:ℝ)^3*M.energyRate^2*c = b*(c/(2*(k:ℝ))) by
    unfold b; field_simp; ring]
  by_contra! w
  have v : Tendsto (fun x => x * (c/(2*(k:ℝ)))) (𝓝[>] b) (𝓝 (b*(c/(2*(k:ℝ))))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id (α:=ℝ)).mul_const _)
  obtain ⟨α,t,z⟩ := ((v.eventually (gt_mem_nhds w)).and eventually_mem_nhdsWithin).exists
  exact (show b < α from z).not_ge (M.seed_budget i p j (M.seed_scale_down i h p a t))

theorem spectral_captures (h : Energy.Scale M R c) (p : 0 < k) (j : 2 ≤ J) (d : 0 < δ)
    (a : ∃ᶠ x in lateBoxes, M.spectralSeed i R k J δ x) :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ∧ 0 < c := by
  have y := pos_of_mul_pos_right (d.trans_le (M.spectral_budget i h p (by omega) a))
    (by positivity)
  have u : 0 < c/(2*(k:ℝ)) := by positivity
  refine ⟨M.seed_captures i p j (show 0 < δ/2/(c/(2*(k:ℝ))) by positivity)
    (M.seed_scale_down i h p a ?_),y⟩
  rw [div_mul_cancel₀ _ u.ne']
  exact half_lt_self d

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.seed_mono
#print axioms WilsonPublicCheck.MatchedModel.seed_scale_down
#print axioms WilsonPublicCheck.MatchedModel.seed_scale_up
#print axioms WilsonPublicCheck.MatchedModel.spectral_budget
#print axioms WilsonPublicCheck.MatchedModel.spectral_captures
