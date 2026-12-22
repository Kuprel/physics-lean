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

theorem first_position (μ : Measure Circle₁) :
    MeasurePreserving (fun z : Phase => z.1.1) (phaseLaw μ) μ := by
  have h : MeasurePreserving Prod.fst (phaseLaw μ) (spatial μ) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have k : MeasurePreserving Prod.fst (spatial μ) μ := ⟨measurable_fst, Measure.fst_prod⟩
  exact k.comp h

end
end Theory.TestGas
