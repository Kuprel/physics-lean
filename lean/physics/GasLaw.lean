import math.GasLaw
import physics.GasBoundary

/-!
# Product measure, volume preservation and the two one-particle laws
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

abbrev initial := phaseLaw boundary

theorem initial_density :
    initial = liouville.withDensity (fun z => ENNReal.ofReal (density z.1.1)) := by
  unfold initial liouville phaseLaw spatial boundary
  rw [prod_withDensity_left density_measurable.ennreal_ofReal]
  exact prod_withDensity_left (density_measurable.ennreal_ofReal.comp measurable_fst)

def hit (t : ℝ) : Set Phase := (fun z => (flow t z).1.1) ⁻¹' window

theorem measurable_hit (t : ℝ) : MeasurableSet (hit t) :=
  window_measurable.preimage (measurable_flow t).fst.fst

theorem at_start (μ : Measure Circle₁) : phaseLaw μ (hit 0) = μ window := by
  simp only [hit, flow_zero]
  exact (first_position μ).measure_preimage window_measurable.nullMeasurableSet

theorem volume_hit (t : ℝ) : liouville (hit t) = ENNReal.ofReal (1/2) := by
  rw [← window_volume]
  exact ((first_position volume).comp (invariant t)).measure_preimage
    window_measurable.nullMeasurableSet

theorem initial_hit : initial (hit 0) = ENNReal.ofReal bias := (at_start boundary).trans boundary_window

theorem mixed_hit : initial (hit (1/2)) = ENNReal.ofReal (1/2) := by
  rw [Measure.prod_apply (measurable_hit _)]
  have h (x : Position) :
      momentLaw (Prod.mk x ⁻¹' hit (1/2)) = volume window :=
    ((measurePreserving_add_left volume x.1).comp period_uniform).measure_preimage
      window_measurable.nullMeasurableSet
  simp_rw [h]
  rw [lintegral_const, measure_univ, mul_one, window_volume]

end
end Theory.TestGas
