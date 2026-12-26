import checks.CheckTraceContraction

/-!
# The optimal squared contraction equals the exponential of minus the threshold
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open PointSpectrum Motion Real
variable {H : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel H)

variable {m A B : ℝ}

theorem band_state (p : threshold M < m) :
    ∃ v : M.hierarchy.H.carrier, v ≠ 0 ∧
      ∀ᵐ z ∂(spectrum M.hierarchy).diag v, time z ∈ Ioo 0 m := by
  have a : ¬ Disjoint M.spectrum (Ioo 0 m) := mt (gap_iff M).mp p.not_ge
  rw [MatchedModel.spectrum,compact_gap_window M.properties.1 isOpen_Ioo] at a
  push Not at a
  obtain ⟨w,_,k⟩ := a
  let v := (M.hierarchy.theory.fields.vector w).val
  let P := spectrum M.hierarchy
  let S := time ⁻¹' Ioo 0 m
  have b : MeasurableSet S := P.measurable measurableSet_Ioo
  refine ⟨P.proj S v,mt (energyLaw_null_iff measurableSet_Ioo _).mpr k,?_⟩
  rw [ae_iff]
  change P.diag (P.proj S v) Sᶜ = 0
  rw [← zero_projection b.compl (valid M.hierarchy),← ContinuousLinearMap.comp_apply,
    P.mul b.compl b,compl_inter_self,zero_projection MeasurableSet.empty (valid M.hierarchy)]
  exact measure_empty

theorem heat_floor (p : threshold M < m) :
    ∃ v : M.hierarchy.H.carrier, v ≠ 0 ∧
      exp (-m) * ‖v‖^2 ≤ ‖excited M.hierarchy v‖^2 := by
  obtain ⟨v,j,g⟩ := band_state M p
  let P := spectrum M.hierarchy
  let := (valid M.hierarchy).finite v
  refine ⟨v,j,?_⟩
  rw [excited,(valid M.hierarchy).integral,← (valid M.hierarchy).total]
  have w : Integrable (fun z => (positiveHeat.val z)^2) (P.diag v) := by
    refine (integrable_const (1:ℝ)).mono' (positiveHeat.meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (positiveHeat.mem z).1 (positiveHeat.mem z).2
  calc
    _ = ∫ _z, exp (-m) ∂P.diag v := by rw [integral_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine integral_mono_ae (integrable_const _) w ?_
      filter_upwards [g] with z u
      rw [square_heat,ite_eq_left u.1]
      exact exp_le_exp.mpr (neg_le_neg u.2.le)

theorem sharp_heat (p : 0 ≤ A) :
    boundOn M.hierarchy A B ↔ A * exp (-threshold M) ≤ B := by
  constructor
  · intro h
    have q : Continuous (fun m => A * exp (-m)) := by fun_prop
    apply le_of_tendsto (q.continuousWithinAt (s:=Ioi (threshold M))
      (x:=threshold M)).tendsto
    filter_upwards [self_mem_nhdsWithin] with m u
    obtain ⟨v,j,f⟩ := heat_floor M u
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr j) 2)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left f p).trans (h.all M.properties.1 v)
  intro u v _
  exact (mul_le_mul_of_nonneg_left (heat_bound M v) p).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right u (sq_nonneg _))

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.band_state
#print axioms WilsonPublicCheck.Trace.heat_floor
#print axioms WilsonPublicCheck.Trace.sharp_heat
