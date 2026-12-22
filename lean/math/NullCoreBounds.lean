import math.NullWaveBounds

/-!
# Bounds for every vector on the coherent core

The probe limits make the continuous profiles independent of
the chosen finite decomposition of a one-particle vector.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

theorem profile_add (v w : Core) (ℏ : ℝ) :
    (v.plus w).profile ℏ = fun z u => v.profile ℏ z u + w.profile ℏ z u :=
  funext fun _ => funext fun _ => Mode.potential_add _ _ _ _

theorem profile_scale (v : Core) (c : ℂ) (ℏ : ℝ) :
    (scale c v).profile ℏ = fun z u => c * v.profile ℏ z u :=
  funext fun _ => funext fun _ => Mode.potential_times _ _ _ _

end Core

end
end Theory.NullStress
