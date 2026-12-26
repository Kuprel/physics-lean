import math.HorizonResponse
import physics.ExperimentalConditions
import physics.Scales

namespace Theory.HeatReadings
noncomputable section
open Filter Topology Real Set RadiationFluid ExperimentalConditions Raychaudhuri Scales
open EinsteinSheet MetricLightSheets LightSheets

variable {P : Profile} {L η : ℝ}

private theorem window (h : BrightnessWindow P actionLength L) :
    ∃ w : ℝ, 0 < w ∧ actionLength < π * L * w ∧
      ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t := by
  obtain ⟨w,span,lower⟩ := h.floor
  refine ⟨w,lt_of_le_of_ne w.val_nonneg ?_,span,lower⟩
  intro e
  have lim : 0 < π * L * (w : ℝ) := actionLength_pos.trans span
  rw [← e,mul_zero] at lim
  exact lt_irrefl _ lim

theorem radiation_profile (h : ThermalProfile P actionLength L) (w : BrightnessWindow P actionLength L) :
    P.Slow actionLength L := by
  obtain ⟨_,pos,span,lower⟩ := window w
  exact profile_of_scans actionLength actionLength_pos h.coefficient h.unit h.start
    h.temperature h.velocity h.tempBound h.freqBound span pos lower

theorem radiation_cut (h : BrightnessWindow P actionLength L) : ∃ c, Cut P actionLength L c := by
  obtain ⟨_,pos,span,lower⟩ := window h
  exact cut_of_window actionLength_pos pos span lower h.comparison

theorem pencils {θ F : ℝ → ℝ} (h : HeatComparison actionLength η 1 θ F) :
    RindlerReadings.pencils actionLength η 1 θ F := by
  filter_upwards [h] with ε probe
  obtain ⟨A,r,s,q⟩ := probe
  have ne : actionLength * 1 / (2 * π) ≠ 0 :=
    div_ne_zero (mul_ne_zero actionLength_pos.ne' one_ne_zero) (by positivity)
  exact ⟨A,fun n => thermal ne ((rates_iff _ _).mpr (r n)),s,q⟩

theorem jacobson_heat_law {θ F : ℝ → ℝ} (h : HeatComparison actionLength η 1 θ F) :
    PremiseLinks.LocalHeat actionLength η 1 θ F :=
  RindlerReadings.jacobson_heat_law (pencils h)

open Horizon

/-- The metric supplies the curvature symmetries and the radiation
profile supplies symmetric stress. The local heat comparisons are on
null tangent pencils with the stated quarter-area coefficient. -/
theorem einstein {a : Arc} (e : Extension a)
    (lab : ∀ t ∈ Icc 0 e.stop, ∀ k, IsLightRay k →
      HeatComparison actionLength (1 / (4 * actionLength * newtonLength)) 1
        (fun s => -quad (contraction ((metricOptics e).R t)) k * s)
        (fun _ => quad (P.tensor t) k)) :
    Sourced (metricOptics e) P newtonLength e.stop := by
  intro t ht
  apply (HorizonResponse.field_iff actionLength_pos.ne' newtonLength_pos.ne'
    (GravityLinks.contraction_symm ((metric_propagation e).riemann t ht))
    (tensor_symmetric P t)).mp
  exact fun k hk => jacobson_heat_law (lab t ht k hk)

theorem entropy_bounds {a : Arc} (e : Extension a)
    (s : ThermalProfile P actionLength e.stop) (w : BrightnessWindow P actionLength e.stop)
    (lab : ∀ t ∈ Icc 0 e.stop, ∀ k, IsLightRay k →
      HeatComparison actionLength (1 / (4 * actionLength * newtonLength)) 1
        (fun u => -quad (contraction ((metricOptics e).R t)) k * u)
        (fun _ => quad (P.tensor t) k)) :
    let O := metricOptics e
    ∃ c, Cut P actionLength e.stop c ∧
      ((O.beam P).fromCut c).Conditions newtonLength actionLength (e.stop-c) ∧
      0 < ((O.beam P).fromCut c).entropy (e.stop-c) ∧
      ((O.beam P).fromCut c).entropy (e.stop-c) ≤
        ((O.J c).det - (O.J e.stop).det) / (4 * (newtonLength * actionLength)) := by
  obtain ⟨c,hc⟩ := radiation_cut w
  have slow := radiation_profile s w
  have prop := metric_propagation e
  have field := einstein e lab
  exact ⟨c,hc,hc.conditions prop field slow newtonLength_pos actionLength_pos,
    hc.entropy_bounds prop field slow newtonLength_pos actionLength_pos⟩

end
end Theory.HeatReadings
