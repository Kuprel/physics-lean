import math.NullCoreBounds
import math.NullProbeBoost

/-!
# Integrability of the moving field and its boost derivative

Work with a bounded measurable displacement of the original cut.
The moving coordinate has velocity bounded by a constant times the
affine distance plus the displacement bound.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

def velocity (b u s : ℝ) := (Real.exp (2*π*s)*(2*π)) * (u-b)

theorem zoom_velocity (b u s : ℝ) : HasDerivAt (zoom b u) (velocity b u s) s := by
  unfold zoom
  simpa [velocity] using
    ((((hasDerivAt_id' s).const_mul (2*π)).exp).mul_const (u-b)).const_add b

variable (v : Core) (ℏ : ℝ) (b : ℂ → ℝ)

def raw (s : ℝ) (p : ℝ × ℂ) :=
  v.derivative ℏ p.2 p.1 * v.solution ℏ p.2 (zoom (b p.2) p.1 s)

def response (s : ℝ) (p : ℝ × ℂ) :=
  v.derivative ℏ p.2 p.1 *
    (v.derivative ℏ p.2 (zoom (b p.2) p.1 s) * velocity (b p.2) p.1 s)

theorem measurable_zoom (h : Measurable b) (s : ℝ) :
    Measurable (fun p : ℝ × ℂ => (p.2,zoom (b p.2) p.1 s)) := by
  unfold zoom
  fun_prop

end Core

end
end Theory.NullStress
