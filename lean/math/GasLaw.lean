import math.GasBoundary

/-!
# Product measure, volume preservation and the two one-particle laws
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

abbrev spatial (μ : Measure Circle₁) : Measure Position :=
  μ.prod ((volume : Measure Circle₁).prod (volume : Measure Circle₁))

abbrev phaseLaw (μ : Measure Circle₁) : Measure Phase := (spatial μ).prod momentLaw
abbrev liouville := phaseLaw volume
abbrev initial := phaseLaw boundary

theorem initial_density :
    initial = liouville.withDensity (fun z => ENNReal.ofReal (density z.1.1)) := by
  unfold initial liouville phaseLaw spatial boundary
  rw [prod_withDensity_left density_measurable.ennreal_ofReal]
  exact prod_withDensity_left (density_measurable.ennreal_ofReal.comp measurable_fst)

theorem translate (d : Position) :
    MeasurePreserving (fun x : Position => x+d) (spatial volume) (spatial volume) :=
  (measurePreserving_add_right volume d.1).prod
    ((measurePreserving_add_right volume d.2.1).prod (measurePreserving_add_right volume d.2.2))

/-- Conditional on any momentum the map is a translation of the torus. -/
theorem invariant (t : ℝ) : MeasurePreserving (flow t) liouville liouville := by
  refine ⟨measurable_flow t, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_flow t) hs,
    Measure.prod_apply_symm ((measurable_flow t) hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun p => ?_
  exact (translate (displacement t p)).measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

def hit (t : ℝ) : Set Phase := (fun z => (flow t z).1.1) ⁻¹' window

theorem measurable_hit (t : ℝ) : MeasurableSet (hit t) :=
  window_measurable.preimage (measurable_flow t).fst.fst

theorem first_position (μ : Measure Circle₁) :
    MeasurePreserving (fun z : Phase => z.1.1) (phaseLaw μ) μ := by
  have h : MeasurePreserving Prod.fst (phaseLaw μ) (spatial μ) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have k : MeasurePreserving Prod.fst (spatial μ) μ := ⟨measurable_fst, Measure.fst_prod⟩
  exact k.comp h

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
