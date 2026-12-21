import checks.CheckWallOrdinary
import checks.CheckWallNormalization
import checks.CheckSlabCeiling

/-!
# Three ordinary readings characterize wall localization

Use the continuum energy excess as a fixed reference value.
The necessity and sufficiency statements preserve the chosen
matched model and axis and keep all three quantifiers in order.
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

def excessTest (k : ℕ) (δ : ℝ) (x : Box) :=
  M.ordinary i k x (δ*M.excess (stamp x.1))

def wideTest : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in lateBoxes, M.excessTest i k δ x

theorem from_excess (p : 0 < k) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in lateBoxes, M.excessTest i k ε x → M.adjacent i k δ x := by
  let B := 28/3*(k:ℝ)^2*M.energyRate + 1
  have m := M.energyRate_nonneg
  have b : 0 < B := by unfold B; positivity
  let δ := ε/B
  have d : 0 < δ := div_pos e b
  refine ⟨δ,d,?_⟩
  have h := (M.normalized_limit i k).eventually
    (gt_mem_nhds (show 28/3*(k:ℝ)^2*M.energyRate < B by unfold B; linarith))
  filter_upwards [h] with x q a
  have r := (div_lt_iff₀ (M.excess_pos (stamp_pos x.1))).mp q
  have j := mul_le_mul_of_nonneg_left r.le d.le
  rw [← mul_assoc δ B,show δ*B=ε from div_mul_cancel₀ _ b.ne'] at j
  have u : M.ordinaryFraction i k δ x := M.ordinary_mono i
    (by rw [mul_left_comm]; exact j) a
  exact M.ordinary_adjacent i p x u

theorem to_excess (p : 0 < k) (e : 0 < ε) (m : 0 < M.energyRate)
    (a : ∃ᶠ x in lateBoxes, M.adjacent i k ε x) : M.wideTest i := by
  let B := 28/3*(k:ℝ)^2*M.energyRate/2
  have b : 0 < B := by unfold B; positivity
  obtain ⟨δ,d,t⟩ := M.adjacent_ordinary i p e
  have h := (M.normalized_limit i k).eventually
    (lt_mem_nhds (show B < 28/3*(k:ℝ)^2*M.energyRate by unfold B at b ⊢; linarith only [b]))
  refine ⟨k,p,δ*B,by positivity,((a.and_eventually t).and_eventually h).mono ?_⟩
  rintro x ⟨⟨q,r⟩,s⟩
  have z := (lt_div_iff₀ (M.excess_pos (stamp_pos x.1))).mp s
  have j := mul_le_mul_of_nonneg_left z.le d.le
  rw [← mul_assoc δ B,mul_left_comm δ] at j
  exact M.ordinary_mono i j (r q)

theorem wide_iff :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ↔
    M.wideTest i := by
  constructor
  · rintro ⟨D,ε,d,p,h⟩
    have m := M.energyRate_nonneg.lt_of_ne fun u =>
      (not_frequently.mpr (M.no_capture_zero i d p u.symm)) h
    obtain ⟨N,n,q⟩ := WallScale.number p
    apply M.to_excess i (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr d))
      (show 0 < ε/(4*(N:ℝ)^2) by positivity) m
    exact (((M.late_capture i D ε).mp h).and_eventually
      (M.capture_adjacent i d n q)).mono fun _ a => a.2 a.1
  rintro ⟨k,p,δ,d,h⟩
  obtain ⟨ε,e,f⟩ := M.from_excess i p d
  have a := (h.and_eventually f).mono fun _ t => t.2 t.1
  exact ⟨64*(k:ℝ)^2,ε/16,by positivity,by positivity,(M.late_capture i _ _).mpr
    ((a.and_eventually (M.adjacent_capture i p)).mono fun _ t => t.2 t.1)⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.excessTest
#print axioms WilsonPublicCheck.MatchedModel.wideTest
#print axioms WilsonPublicCheck.MatchedModel.from_excess
#print axioms WilsonPublicCheck.MatchedModel.to_excess
#print axioms WilsonPublicCheck.MatchedModel.wide_iff
