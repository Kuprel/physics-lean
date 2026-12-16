import FromAxioms.PairingThermal
import FromAxioms.PairingGap

/-!
# Weak-coupling BCS asymptotics from both gap equations

Write E for the energy cutoff, w = g N₀ for the dimensionless coupling
and T for k_B times the critical temperature. The thermal integral uses
the dimensionless energy x = ξ/T. Its endpoint R = E/T is solved for
here, including existence and uniqueness.
-/
namespace FromAxioms.Pairing
open MeasureTheory Real Set Filter Topology
noncomputable section

theorem thermal_finite {R : ℝ} (hr : 0 ≤ R) :
    IntervalIntegrable (fun x => Real.tanh (x/2)/x) volume 0 R := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (correction_int.mono_set Ioc_subset_Ioi_self)
  simp_rw [kernel]
  exact (base_finite hr).sub hi

theorem thermal_strict {R : ℝ} (hr : 0 ≤ R) : StrictMonoOn thermal (Icc 0 R) := by
  have hc := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff').mp (thermal_finite hr))
  rw [uIcc_of_le hr] at hc
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro x hx
  rw [interior_Icc] at hx
  have h := hx.1
  have hm : Measurable fun t => Real.tanh (t/2)/t := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  have ht : ContinuousAt (fun t => Real.tanh (t/2)/t) x := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    apply ContinuousAt.div _ continuousAt_id h.ne'
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.cosh_pos _).ne'
  have hd : HasDerivAt thermal (Real.tanh (x/2)/x) x :=
    intervalIntegral.integral_hasDerivAt_right (thermal_finite h.le)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter ht
  change 0 < deriv thermal x
  rw [hd.deriv,Real.tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)) h

theorem thermal_increasing : StrictMonoOn thermal (Ici 0) := by
  intro x hx y hy h
  exact thermal_strict hy ⟨hx,h.le⟩ ⟨hy,le_rfl⟩ h

theorem solve {w : ℝ} (hw : 0 < w) : ∃! R : ℝ, 0 < R ∧ thermal R = w⁻¹ := by
  have ht : Tendsto thermal atTop atTop := by
    simpa using Real.tendsto_log_atTop.atTop_add thermal_limit
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually
    (eventually_ge_atTop w⁻¹))).exists
  have hc := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff').mp (thermal_finite hb))
  rw [uIcc_of_le hb] at hc
  have hz : thermal 0 = 0 := by simp [thermal]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (f := thermal) hb hc
    (show w⁻¹ ∈ Icc (thermal 0) (thermal b) from ⟨hz.symm ▸ (inv_pos.mpr hw).le,h⟩)
  have hp : 0 < r := lt_of_le_of_ne hr.1 fun e => by
    rw [← e,hz] at he
    exact (inv_pos.mpr hw).ne he
  exact ⟨r,⟨hp,he⟩,fun y hy => thermal_increasing.injOn hy.1.le hp.le (hy.2.trans he.symm)⟩

def cutoffRatio (w : ℝ) := if hw : 0 < w then (solve hw).choose else 0
def critical (E w : ℝ) := E / cutoffRatio w

theorem spec {w : ℝ} (hw : 0 < w) : 0 < cutoffRatio w ∧ thermal (cutoffRatio w) = w⁻¹ := by
  rw [cutoffRatio,dif_pos hw]
  exact (solve hw).choose_spec.1

theorem critical_equation {E T w : ℝ} (he : 0 < E) (ht : 0 < T) (hw : 0 < w) :
    thermal (E/T) = w⁻¹ ↔ T = critical E w := by
  have hr := (spec hw).1
  rw [critical, eq_div_iff hr.ne']
  constructor
  · intro h
    have e := thermal_increasing.injOn (show E/T ∈ Ici 0 from (div_pos he ht).le)
      hr.le (h.trans (spec hw).2.symm)
    rw [div_eq_iff ht.ne'] at e
    rw [mul_comm,← e]
  · intro h
    rw [← h,mul_comm T,mul_div_cancel_right₀ _ ht.ne']
    exact (spec hw).2

theorem cutoff_limit : Tendsto cutoffRatio (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually
    (eventually_ge_atTop (thermal (max 0 b)))] with w hw h
  have hs := spec hw
  exact (le_max_right (0:ℝ) b).trans ((thermal_increasing.le_iff_le
    (le_max_left 0 b) hs.1.le).mp (h.trans_eq hs.2.symm))

theorem ratio {E : ℝ} (he : 0 < E) :
    Tendsto (fun w => gap E w / critical E w) (𝓝[>] 0)
      (𝓝 (π * exp (-eulerMascheroniConstant))) := by
  have h := (weak he).mul (((Real.continuous_exp.tendsto _).comp (thermal_limit.comp cutoff_limit).neg).const_mul 2)
  rw [neg_sub, sub_eq_add_neg, Real.exp_add,Real.exp_log (by positivity),
    one_mul,← mul_assoc,show 2*(π/2) = π by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hs := spec hw
  simp only [Function.comp_apply,hs.2,neg_sub,critical]
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hs.1]
  have hp := hs.1
  field_simp

theorem positive_solutions {E w : ℝ} (he : 0 < E) (hw : 0 < w) :
    0 < gap E w ∧ zeroIntegral E (gap E w) = w⁻¹ ∧
    0 < critical E w ∧ thermal (E / critical E w) = w⁻¹ := by
  have hg : 0 < gap E w := div_pos he (sinh_pos_iff.mpr (inv_pos.mpr hw))
  have ht : 0 < critical E w := div_pos he (spec hw).1
  exact ⟨hg,(zero_equation hg hw).mpr rfl,ht,(critical_equation he ht hw).mpr rfl⟩

/-- Any positive solutions of the two cutoff equations give both
weak-coupling limits. No asymptotic relation between them is an input. -/
theorem weak_coupling {E : ℝ} (he : 0 < E) (Δ T : ℝ → ℝ)
    (sol : ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < Δ w ∧ zeroIntegral E (Δ w) = w⁻¹ ∧
      0 < T w ∧ thermal (E / T w) = w⁻¹) :
    Tendsto (fun w => Δ w / (2*E*exp (-w⁻¹))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun w => Δ w / T w) (𝓝[>] 0) (𝓝 (π * exp (-eulerMascheroniConstant))) := by
  constructor
  · refine (weak he).congr' ?_
    filter_upwards [self_mem_nhdsWithin,sol] with w hw h
    rw [(zero_equation h.1 hw).mp h.2.1]
  · refine (ratio he).congr' ?_
    filter_upwards [self_mem_nhdsWithin,sol] with w hw h
    rw [(zero_equation h.1 hw).mp h.2.1,(critical_equation he h.2.2.1 hw).mp h.2.2.2]
end
end FromAxioms.Pairing
