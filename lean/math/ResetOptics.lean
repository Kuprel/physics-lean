import math.ResetFlux
import math.NullSlab

/-!
# Solving the linearized optical equations for the reset

Start with unit area and zero expansion. In affine coordinates
T(x(v)) = ℏ flux(v) / J(v)². Integrate the two equations with the
actual source. The area estimate uses its first moment about the
final cut, not its unweighted integral.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

def integrated (R : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ v in (0:ℝ)..chart R s, f v

variable {G ℏ R s : ℝ}

theorem x_cont (R : ℝ) : Continuous (x R) :=
  continuous_iff_continuousAt.mpr fun v => (x_rate R v).continuousAt

theorem J_cont (R : ℝ) : Continuous (J R) := by unfold J; fun_prop

theorem integrated_rate (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (h : Continuous f) :
    HasDerivAt (integrated R f) (f (chart R s) * (J R (chart R s))⁻¹) s :=
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).comp s (chart_rate hr hs)

end
end Theory.LocalReset
