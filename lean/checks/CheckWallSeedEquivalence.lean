import checks.CheckWallSeedScale

/-!
# A criterion using only single row probes at time power four

A test on a row is equivalent to the ordinary wall test with the
same mass reading. The constants and width multiplier may change.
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

def spectralTest (R : ℝ → ℝ) : Prop :=
  ∃ k J : ℕ, 0 < k ∧ (J=2 ∨ J=3) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ᶠ x in lateBoxes, M.spectralSeed i R k J δ x

theorem spectral_iff (h : Energy.Scale M R c) :
    M.spectralTest i R ↔ M.referenceTest i R := by
  rw [M.reference_iff i h,← M.wide_iff i]
  constructor
  · rintro ⟨k,J,p,j,δ,d,a⟩
    exact M.spectral_captures i h p (by omega) d a
  rintro ⟨r,w⟩
  obtain ⟨k,J,p,j,α,u,v⟩ := (M.seed_iff i).mp r
  have b : 0 < α*(c/(2*(k:ℝ))) := by positivity
  exact ⟨k,J,p,j,_,half_pos b,M.seed_scale_up i h p v (half_lt_self b)⟩

theorem spectral_full :
    M.spectralTest i (Energy.energyReading M) ↔
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x :=
  (M.spectral_iff i (Energy.full_scale M)).trans (M.full_reference i)

theorem spectral_atom :
    M.spectralTest i (Energy.firstMass M) ↔
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ∧
      0 < Energy.masses M {M.energyRate} :=
  (M.spectral_iff i (Energy.mass_scale M)).trans (M.atom_reference i)

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.spectralTest
#print axioms WilsonPublicCheck.MatchedModel.spectral_iff
#print axioms WilsonPublicCheck.MatchedModel.spectral_full
#print axioms WilsonPublicCheck.MatchedModel.spectral_atom
