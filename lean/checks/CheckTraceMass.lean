import checks.CheckTraceReading
import checks.CheckTraceUV
import checks.CheckTraceThreshold
import physics.AbelInversion

/-!
# The unique invariant-mass law of the selected stress trace

The measure is constructed for each matched Wilson refinement.
Its ultraviolet limit and the lower threshold refer to this same
measure. No gap or pole assumption enters the representation.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open RadialTrace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem mass_exists : ∃! μ, MassUV.Law M.tracePair μ :=
  triples.canonical (rows M) (trace_cluster M)

def mass := (mass_exists M).choose

theorem mass_law : MassUV.Law M.tracePair (mass M) :=
  (mass_exists M).choose_spec.1

theorem mass_eq {μ : Measure ℝ} (r : MassUV.Law M.tracePair μ) : μ = mass M :=
  (mass_exists M).choose_spec.2 _ r

theorem mass_reading :
    LaplaceTests.Represents (RadialTrace.reading M.tracePair) (mass M) :=
  (triples.iff_reading (rows M) (trace_cluster M)).mp (mass_law M)

theorem mass_samples : MassProfile.Represents M.tracePair (mass M) :=
  samples (mass_law M)

theorem mass_growth :
    Tendsto (fun R : ℝ => (Real.log R)^2 / R^6 * (mass M).real (Icc 0 R)) atTop
      (𝓝 ((Module.finrank ℝ G.val.lieAlgebra : ℝ)/(768*Real.pi^4))) :=
  M.high_mass_interval (mass_law M)

theorem gap_support {m : ℝ} (d : Disjoint M.spectrum (Ioo 0 m)) : mass M (Iio m) = 0 :=
  none_below M (mass_samples M) d

theorem gap_residue {m : ℝ} (p : 0 < m) (d : Disjoint M.spectrum (Ioo 0 m)) :
    Tendsto (fun n : ℕ => M.tracePair (n+1:ℝ) / MassProfile.kernel (n+1:ℝ) m)
      atTop (𝓝 ((mass M).real {m})) :=
  limit_weight M (mass_samples M) p d

theorem mass_criterion :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) mass ↔
      ∃ N : MatchedModel G, ∃ m η : ℝ, 0 < m ∧ 0 < η ∧
        Disjoint N.spectrum (Ioo 0 m) ∧ MassProfile.test N.tracePair m η :=
  criterion mass mass_samples

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.mass_exists
#print axioms WilsonPublicCheck.Trace.mass
#print axioms WilsonPublicCheck.Trace.mass_law
#print axioms WilsonPublicCheck.Trace.mass_eq
#print axioms WilsonPublicCheck.Trace.mass_reading
#print axioms WilsonPublicCheck.Trace.mass_samples
#print axioms WilsonPublicCheck.Trace.mass_growth
#print axioms WilsonPublicCheck.Trace.gap_support
#print axioms WilsonPublicCheck.Trace.gap_residue
#print axioms WilsonPublicCheck.Trace.mass_criterion
