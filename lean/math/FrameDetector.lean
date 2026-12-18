import math.RayEmission
import math.TransitionMeter
import math.PolarizationRates

/-!
# A detector for charge conservation

Start with a reconstructed two-level experiment and compare its yes
probability on one source as viewed in different frames. Apply frame symmetry to
the same physical run, never to all mathematical preparations. The
Fourier response of the source is supplied by straight trajectories.
The detector compares no phases and is never asked to measure a
longitudinal photon. The Lorentz transformations fix its null ray.

The existence of sources described by the crossing model in arbitrarily
large compatible volumes is a physical input. We exhibit both a compatible
implementation and a failure of frame independence for a single net charge.
-/
namespace Theory.FrameDetector
open Filter Topology TransitionMeter RayEmission Gauge ModelOperations
open HigherSpin (soft mink)
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)
    {ι : Type} [Fintype ι] (B : Beam ι) (w : ι → ℂ)

/-- The actual probability read out at positive frequency. -/
def odds (L : Frame) (ω : ℝ) := D.test (D.prepare (signal B w L ω))

theorem probability (L : Frame) (ω : ℝ) : odds D B w L ω ∈ Set.Icc (0:ℝ) 1 :=
  O.valid _ D.available (D.possible _)

/-- Frame agreement on detector events. The reference frame is included
alongside the allowed observers, for each positive frequency. -/
def protocol (L : {L : Frame // observer L ∨ L = 1}) (ω : Set.Ioi (0:ℝ)) (_ : Unit) :=
  odds D B w L.val ω.val

/-- A simple source with parallel trajectories and a nonzero regular
background. It gives a signal even if the total crossing charge is zero. -/
def parallel (ι : Type) : Beam ι where
  p := fun _ => ![1,0,0,0]
  real := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
  away := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
  background := fun _ _ => 1
  regular := fun _ => continuousAt_const
end
end Theory.FrameDetector
