import checks.CheckTracePole
import physics.MassAsymptotic

/-!
# Ultraviolet growth of any invariant-mass representation of the trace

The measure includes the full common prefactor of the kernel.
The hierarchy supplies the short-distance asymptotic. No regular
variation, monotonic density or gap hypothesis on the measure is used.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory.MassUV YangMills MeasureTheory Set Filter Topology

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) {μ : Measure ℝ}

theorem high_mass (r : Law M.tracePair μ) :
    Tendsto (fun R : ℝ => (Real.log R)^2 / R^6 * μ.real (Iic R)) atTop
      (𝓝 ((Module.finrank ℝ G.val.lieAlgebra : ℝ)/(768*Real.pi^4))) := by
  have u := ultraviolet r M.trace_short.1 M.trace_short.2
  rwa [show traceUV G / 2304 = (Module.finrank ℝ G.val.lieAlgebra : ℝ)/(768*Real.pi^4)
    by unfold traceUV; ring] at u

theorem high_mass_interval (r : Law M.tracePair μ) :
    Tendsto (fun R : ℝ => (Real.log R)^2 / R^6 * μ.real (Icc 0 R)) atTop
      (𝓝 ((Module.finrank ℝ G.val.lieAlgebra : ℝ)/(768*Real.pi^4))) := by
  refine (M.high_mass r).congr fun R => ?_
  have e : Iic R =ᵐ[μ] Icc 0 R := by
    filter_upwards [Theory.MassLaplace.supported.mp r.support] with x v
    exact propext ⟨fun h => ⟨v,h⟩,fun h => h.2⟩
  rw [measureReal_congr e]

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.high_mass
#print axioms WilsonPublicCheck.MatchedModel.high_mass_interval
