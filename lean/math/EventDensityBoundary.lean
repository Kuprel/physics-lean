import math.EventBoundaryCorrection
import math.EventCubicEnergy
import math.EventFiniteObstruction
import math.EventFinitePressure

/-!
# Radial pressure and the sharp density bound from 48 probabilities

In any model with these four exact geometric outputs the pressure
forces an absolute lower bound. Every value above or equal to that
bound occurs already at fixed lapse in the original halo family.
With uncertain outputs one still gets a stable one-sided bound.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics AxisSurvey.Span

def target : Result := ((20,160,1/3),401/640)

def Possible (z : Evidence) (j : ℕ) (y : ℝ) : Prop :=
  ∃ (G : Exterior) (U : Factor G) (A B C : Flash G),
    U.Dominant ∧ Consistent U A B C j z ∧
      conclusion U B = target ∧ U.density B.o = y

variable {A C : Flash Halo.model} {j : ℕ} {z : Evidence}

def forecast (W : Set Result) (τ : ℝ) (j : ℕ) (z : Evidence) :=
  ∀ {G : Exterior} {U : Factor G} {A B C : Flash G},
    Consistent U A B C j z → conclusion U B ∈ W ∧ |U.pressure B.o + 77/1280| < τ ∧
    (U.Dominant → 77/1280-τ < U.density B.o)

end
end Theory.EventGeometry.Spherical.Radial.Perturb
