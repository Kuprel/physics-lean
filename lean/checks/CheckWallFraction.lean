import checks.CheckSlabCeiling
import math.WallEllipse

/-!
# The spectral interval in terms of width and fraction

The optimized row bound applies to the very same matched refinement
that realizes the registered wall test.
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

open WallBessel
variable {D ε : ℝ}

theorem exact_row (d : 0 < D) (e : 0 < ε)
    (h : ∃ᶠ x in late, (M.wallTable i).captures D ε x) :
    Limit 1 (D*(27/5*M.energyRate)) ε := by
  apply WallBessel.fixed_limit (M.odd_rows i) d e _ h
  apply (M.three_limit i.property).congr
  intro x
  change stamp x.1*M.unitBend i.val x/M.unitLoss i.val x =
    stamp x.1*(2*M.unitBend i.val x)/(2*M.unitLoss i.val x)
  rw [mul_left_comm,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem fraction_rate (d : 0 < D) (e : 0 < ε)
    (h : ∃ᶠ x in late, (M.wallTable i).captures D ε x) :
    ε^2 < penalty ε ∧ 5*penalty ε/(27*D) ≤ M.energyRate := by
  refine ⟨stronger e (M.strict_fraction i d h).le,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [required (M.exact_row i d e h) e]

theorem fraction_spectrum (d : 0 < D) (e : 0 < ε)
    (h : ∃ᶠ x in late, (M.wallTable i).captures D ε x) :
    0 < penalty ε/(43200000*D) ∧
      Disjoint M.spectrum (Ioo 0 (penalty ε/(43200000*D))) := by
  obtain ⟨s,b⟩ := M.fraction_rate i d e h
  have v := (sq_nonneg ε).trans_lt s
  have p : 0 < 5*penalty ε/(27*D) := by positivity
  have a := M.data.energy_gap p ((M.fast_iff p).mpr b)
  rw [show 5*penalty ε/(27*D)/8000000 = penalty ε/(43200000*D) by ring] at a
  exact ⟨by positivity,a⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.exact_row
#print axioms WilsonPublicCheck.MatchedModel.fraction_rate
#print axioms WilsonPublicCheck.MatchedModel.fraction_spectrum
