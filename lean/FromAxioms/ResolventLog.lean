import FromAxioms.VacuumRecovery

/-!
# The logarithm from resolvents

Write p for minus the relative modular logarithm. Integration in the
positive resolvent parameter returns p with its sign. Absolute
integrability of p is enough to interchange the two integrals.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open Real MeasureTheory Set Filter Topology CutEntropy

def gap (p r : ℝ) := 1/(1+r) - 1/(exp p+r)

theorem gap_log (p : ℝ) :
    Integrable (fun r : Param => gap p r) spectralMeasure ∧
    (∫ r : Param, gap p r ∂spectralMeasure) = p ∧
    (∫ r : Param, ‖gap p r‖ ∂spectralMeasure) = ‖p‖ := by
  let g := fun r => log (1+r) - log (exp p+r)
  have d : ∀ r ∈ Ici (0:ℝ), HasDerivAt g (gap p r) r := by
    intro r hr
    have h : 0 ≤ r := hr
    exact (((hasDerivAt_id' r).const_add 1).log (by dsimp; positivity)).sub
      (((hasDerivAt_id' r).const_add (exp p)).log (by dsimp; positivity))
  have l : Tendsto g atTop (𝓝 0) := by
    have t : Tendsto (fun r => exp p + r) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (exp_pos p).le) tendsto_id
    have q := ((t.const_div_atTop (1-exp p)).const_add 1).log
      (show (1:ℝ)+0 ≠ 0 by norm_num)
    rw [add_zero,log_one] at q
    refine q.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold g
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have v : 0 - g 0 = p := by simp [g]
  unfold spectralMeasure
  rw [integral_subtype_comap measurableSet_Ioi (gap p)]
  rcases le_total 0 p with hp|hp
  · have n : ∀ r ∈ Ioi (0:ℝ), 0 ≤ gap p r := fun r hr =>
      sub_nonneg.mpr (one_div_le_one_div_of_le (add_pos zero_lt_one hr)
        (add_le_add_left (one_le_exp_iff.mpr hp) _))
    have e := (integral_Ioi_of_hasDerivAt_of_nonneg' d n l).trans v
    refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
      (integrableOn_Ioi_deriv_of_nonneg' d n l),e,?_⟩
    rw [Real.norm_of_nonneg hp]
    conv_rhs => rw [← e,← integral_subtype_comap measurableSet_Ioi (gap p)]
    exact integral_congr_ae (.of_forall fun r => Real.norm_of_nonneg (n _ r.property))
  have n : ∀ r ∈ Ioi (0:ℝ), gap p r ≤ 0 := fun r hr =>
    sub_nonpos.mpr (one_div_le_one_div_of_le (add_pos (exp_pos p) hr)
      (add_le_add_left (exp_le_one_iff.mpr hp) _))
  have e := (integral_Ioi_of_hasDerivAt_of_nonpos' d n l).trans v
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
    (integrableOn_Ioi_deriv_of_nonpos' d n l),e,?_⟩
  rw [Real.norm_of_nonpos hp]
  conv_rhs => rw [← e,← integral_subtype_comap measurableSet_Ioi (gap p),← integral_neg]
  exact integral_congr_ae (.of_forall fun r => Real.norm_of_nonpos (n _ r.property))

theorem gap_expectation {ν : Measure ℝ} [IsFiniteMeasure ν]
    (i : Integrable (fun p => p) ν) :
    Integrable (fun r : Param => ∫ p, gap p r ∂ν) spectralMeasure ∧
    (∫ r : Param, (∫ p, gap p r ∂ν) ∂spectralMeasure) = ∫ p, p ∂ν := by
  let : SigmaFinite spectralMeasure := by
    apply SigmaFinite.of_map _ (show Measurable (Subtype.val : Param → ℝ) from measurable_subtype_coe).aemeasurable
    unfold spectralMeasure
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance
  have m : Measurable (fun z : ℝ × Param => gap z.1 z.2) := by unfold gap; fun_prop
  have h : Integrable (fun z : ℝ × Param => gap z.1 z.2) (ν.prod spectralMeasure) :=
    (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨.of_forall fun p => (gap_log p).1,i.norm.congr (.of_forall fun p => (gap_log p).2.2.symm)⟩
  refine ⟨h.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=fun p (r : Param) => gap p r) h]
  exact integral_congr_ae (.of_forall fun p => (gap_log p).2.1)

end
end FromAxioms.RelativeGraph
