import checks.CheckWallSeedBox

/-!
# An equivalent U24 test for individual detector responses

The longitudinal offset factor can be selected once and for all.
Sufficiency holds for any integer factor of at least two.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

open UnsolvedTargets UnsolvedTargets.Infrared

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def seedTest : Prop :=
  ∃ k J : ℕ, 0 < k ∧ (J=2 ∨ J=3) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in lateBoxes, M.seedBox i k J δ x

theorem seed_captures {k J : ℕ} {δ : ℝ} (p : 0 < k) (j : 2 ≤ J) (e : 0 < δ)
    (q : ∃ᶠ x in lateBoxes, M.seedBox i k J δ x) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x := by
  obtain ⟨ε,d,h⟩ := M.seed_adjacent i p j e
  have f := (q.and_eventually h).mono fun _ t => t.2 t.1
  have u := Nat.mul_pos (show 0 < J by omega) p
  exact ⟨64*((J*k:ℕ):ℝ)^2,ε/16,by positivity,by positivity,(M.late_capture i _ _).mpr
    ((f.and_eventually (M.adjacent_capture i u)).mono fun _ t => t.2 t.1)⟩

theorem seed_iff :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ↔
    M.seedTest i := by
  constructor
  · intro h
    obtain ⟨k,p,ε,e,r⟩ := (M.wide_iff i).mp h
    by_cases b : ∃ᶠ x in lateBoxes, M.seedBox i k 2 (ε/4) x
    · exact ⟨k,2,p,Or.inl rfl,ε/4,by positivity,b⟩
    exact ⟨k,3,p,Or.inr rfl,ε/4,by positivity,
      (r.and_eventually (not_frequently.mp b)).mono fun x v =>
        (M.seed_cases i p e x v.1).resolve_left v.2⟩
  rintro ⟨k,J,p,j,δ,d,q⟩
  exact M.seed_captures i p (by omega) d q

end MatchedModel

def SeedLocalization :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, M.seedTest i

theorem seed_iff : WilsonLocalization ↔ SeedLocalization := by
  constructor
  · intro a G
    obtain ⟨M,i,h⟩ := a G
    exact ⟨M,i,(M.seed_iff i).mp h⟩
  intro a G
  obtain ⟨M,i,h⟩ := a G
  exact ⟨M,i,(M.seed_iff i).mpr h⟩

theorem matched_of_seed (h : SeedLocalization) : MatchedGap :=
  matched_of_localization (seed_iff.mpr h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.seedTest
#print axioms WilsonPublicCheck.MatchedModel.seed_captures
#print axioms WilsonPublicCheck.MatchedModel.seed_iff
#print axioms WilsonPublicCheck.SeedLocalization
#print axioms WilsonPublicCheck.seed_iff
#print axioms WilsonPublicCheck.matched_of_seed
