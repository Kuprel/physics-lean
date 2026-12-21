import checks.CheckWallArrayScale

/-!
# Wall arrays tested against the two mass readings

A bound at the pure exponential scale would force a quantitative
atom in addition to odd localization. A lower bound using the full
reading only requires the corresponding mass distribution.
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

theorem array_reference (h : Energy.Scale M R c) (p : 0 < k) (j : 2 ≤ J)
    (a : 0 < α) (b : 0 < B) (q : ∃ᶠ x in lateBoxes, M.spectralArray i R k J α B x) :
    M.referenceTest i R := by
  rw [M.reference_iff i h,← M.wide_iff i]
  exact M.spectral_captures i h p j (show 0 < 4*(k:ℝ)^2*α^2/B by positivity)
    (q.mono fun _ u => M.spectral_array_seed i h p a b u)

theorem array_full (p : 0 < k) (j : 2 ≤ J) (a : 0 < α) (b : 0 < B)
    (q : ∃ᶠ x in lateBoxes, M.spectralArray i (Energy.energyReading M) k J α B x) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x :=
  (M.full_reference i).mp (M.array_reference i (Energy.full_scale M) p j a b q)

theorem array_atom (p : 0 < k) (j : 2 ≤ J) (a : 0 < α) (b : 0 < B)
    (q : ∃ᶠ x in lateBoxes, M.spectralArray i (Energy.firstMass M) k J α B x) :
    (∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures D ε x) ∧
      0 < Energy.masses M {M.energyRate} :=
  (M.atom_reference i).mp (M.array_reference i (Energy.mass_scale M) p j a b q)

theorem array_atom_budget (p : 0 < k) (j : 0 < J) (a : 0 < α) (b : 0 < B)
    (q : ∃ᶠ x in lateBoxes, M.spectralArray i (Energy.firstMass M) k J α B x) :
    α^2/B ≤ 378*(J:ℝ)^2*k*M.energyRate^4*MassProfile.profile M.energyRate 0*
      (Energy.masses M).real {M.energyRate} := by
  have h := Energy.mass_scale M
  have y := M.spectral_budget i h p j (q.mono fun _ u => M.spectral_array_seed i h p a b u)
  apply le_of_mul_le_mul_left _ (show 0 < 4*(k:ℝ)^2 by positivity)
  rw [← mul_div_assoc]
  refine y.trans_eq ?_
  unfold Energy.coefficient
  ring

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.array_reference
#print axioms WilsonPublicCheck.MatchedModel.array_full
#print axioms WilsonPublicCheck.MatchedModel.array_atom
#print axioms WilsonPublicCheck.MatchedModel.array_atom_budget
