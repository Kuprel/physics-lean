import math.TraceInfraredLimit
import checks.CheckTraceSuppression
import checks.CheckTraceParticle

/-!
# Long-distance bounds and the endpoint test without assuming a gap

If the endpoint carries trace weight then it is positive. Thus the
physical threshold can be tested even if it is initially allowed to
be zero.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {H : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel H)

open MassLaplace Motion Real

theorem line_tail {b : ℝ} (p : 0 < b) :
    IntegrableOn (fun t => t^3 * RadialTrace.reading M.tracePair t) (Ioi b) := by
  simpa only [one_mul] using TraceInfrared.cubic
    (mass_reading M) (no_massless M) (inverse_fourth M) zero_lt_one p

theorem trace_tail {b : ℝ} (p : 0 < b) :
    IntegrableOn (fun t => t^5 * M.tracePair t) (Ioi b) :=
  TraceInfrared.fifth (mass_reading M) (no_massless M) (inverse_fourth M) (mass_law M) p

theorem fourth_line :
    Tendsto (fun t => t^4 * RadialTrace.reading M.tracePair t) atTop (𝓝 0) :=
  TraceInfrared.line_decay (mass_reading M) (no_massless M) (inverse_fourth M)

theorem sixth_trace :
    Tendsto (fun t => t^6 * M.tracePair t) atTop (𝓝 0) :=
  TraceInfrared.local_decay (mass_reading M) (no_massless M) (inverse_fourth M) (mass_law M)

theorem visible_gap (p : 0 < mass M {threshold M}) : 0 < threshold M := by
  refine (threshold_nonneg M).lt_of_ne ?_
  intro e
  rw [← e,no_massless M] at p
  exact lt_irrefl _ p

theorem endpoint_iff :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel H => N.spectrum) mass ↔
      ∃ N : MatchedModel H, ∃ η : ℝ, 0 < η ∧ isolated (mass N) (threshold N) η := by
  rw [particle_criterion (G:=H)]
  constructor
  · rintro ⟨N,_,q,η,d,j⟩
    exact ⟨N,η,d,(at_threshold N η).mpr ⟨q,j⟩⟩
  rintro ⟨N,η,d,j⟩
  obtain ⟨p,q⟩ := (at_threshold N η).mp j
  exact ⟨N,visible_gap N j.1,p,η,d,q⟩

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.line_tail
#print axioms WilsonPublicCheck.Trace.trace_tail
#print axioms WilsonPublicCheck.Trace.fourth_line
#print axioms WilsonPublicCheck.Trace.sixth_trace
#print axioms WilsonPublicCheck.Trace.visible_gap
#print axioms WilsonPublicCheck.Trace.endpoint_iff
