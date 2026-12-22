import math.MassPoint
import CheckMatchedValues

/-!
# The scalar pole test on a matched Wilson hierarchy

The centered trace and the Hamiltonian refer to the same refinement.
A nonnegative invariant-mass representation is an explicit hypothesis.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory.MassProfile YangMills MeasureTheory Set Filter Topology

variable {G : {g : GaugeGroup // g.IsSimple}}

def tracePair (M : MatchedModel G) (t : ℝ) := (M.hierarchy.traceTwo t).re

def traceUV (G : {g : GaugeGroup // g.IsSimple}) :=
  3*(Module.finrank ℝ G.val.lieAlgebra : ℝ)/Real.pi^4

theorem trace_short (M : MatchedModel G) : 0 < traceUV G ∧
    Tendsto (fun t => t^8*(Real.log t⁻¹)^2*M.tracePair t) (𝓝[>] 0) (𝓝 (traceUV G)) := by
  have a := M.refinement.continuum.trace
  refine ⟨a.amplitudePositive,?_⟩
  simpa only [Function.comp_def,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re,traceUV,tracePair]
    using! Complex.continuous_re.continuousAt.tendsto.comp a.shortDistance

theorem trace_criterion (ρ : MatchedModel G → Measure ℝ)
    (r : ∀ M, Represents M.tracePair (ρ M)) :
    UnsolvedTargets.lightestScalarGlueball (fun M => M.spectrum) ρ ↔
      ∃ M : MatchedModel G, ∃ m η : ℝ, 0 < m ∧ 0 < η ∧
        IsLeast (M.spectrum ∩ Ioi 0) m ∧ Theory.MassProfile.test M.tracePair m η := by
  rw [point_criterion _ _ _ r]
  constructor
  · rintro ⟨M,m,η,p,d,_,_,l,h⟩
    exact ⟨M,m,η,p,d,l,h⟩
  rintro ⟨M,m,η,p,d,l,h⟩
  obtain ⟨_,_,_,_,_,v,u,_⟩ := M.properties
  exact ⟨M,m,η,p,d,v,u,l,h⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.traceUV
#print axioms WilsonPublicCheck.MatchedModel.trace_short
#print axioms WilsonPublicCheck.MatchedModel.tracePair
#print axioms WilsonPublicCheck.MatchedModel.trace_criterion
