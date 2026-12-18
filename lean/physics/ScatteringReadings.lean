import math.ScatteringReadings
import math.SpectralBounds
import physics.Axioms
import physics.ExperimentalConditions

namespace Theory.ScatteringReadings
noncomputable section
open Filter Topology Axioms ExperimentalConditions SoftShell TreePoles Emission Forces QEDScattering

/-- The frame comparison is on probabilities. Neither a complex
amplitude nor its derivative is assumed invariant. -/
theorem compare {F : Type*} {r : F → Readings} (same : A22 r) (f g : F) :
    decode (r f) none = decode (r g) none ∧ amplitude (r f) = amplitude (r g) := by
  rw [show r f = r g from funext fun k => funext (same f g k)]
  exact ⟨rfl,rfl⟩
end
end Theory.ScatteringReadings

namespace Theory
noncomputable section
open Filter Topology Axioms ExperimentalConditions SoftShell TreePoles Emission HigherSpin ScatteringReadings
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Forces QEDScattering

variable {k : Labels ι} {j : ℕ} {d : Data X Y} {r : Readings}

theorem ExperimentalConditions.ScatteringRun.calibration (h : ScatteringRun k j d r) : Calibration k j pol d r where
  shell i := ⟨h.smooth i,h.annihilate i,h.states i⟩
  ray := h.ray
  line i := ⟨h.lineBound i,h.lineCorrect i⟩
  longitudinal i := ⟨h.regular i,h.longitudinal i⟩
  smoothSource := h.smoothSource
  equilibrium := h.equilibrium
  follows := h.follows
  equation := h.equation
  detector := h.detector
  inside := ⟨h.insideBound,h.insideCorrect⟩
  baseline := h.baseline
  hard := h.hard
  drive := by
    filter_upwards [h.initial,h.response,h.output] with t start response out
    exact ⟨start,response,out⟩

theorem ExperimentalConditions.ScatteringRun.of_calibration (h : Calibration k j pol d r) :
    ScatteringRun k j d r where
  smooth i := (h.shell i).smooth
  annihilate i := (h.shell i).annihilate
  states i := (h.shell i).states
  ray := h.ray
  lineBound i := (h.line i).lower
  lineCorrect i := (h.line i).correct
  regular i := (h.longitudinal i).regular
  longitudinal i := (h.longitudinal i).longitudinal
  smoothSource := h.smoothSource
  equilibrium := h.equilibrium
  follows := h.follows
  equation := h.equation
  detector := h.detector
  insideBound := h.inside.lower
  insideCorrect := h.inside.correct
  baseline := h.baseline
  hard := h.hard
  initial := h.drive.mono fun _ h => h.1
  response := h.drive.mono fun _ h => h.2.1
  output := h.drive.mono fun _ h => h.2.2

theorem ExperimentalConditions.ScatteringFrames.allowed {D : ℝ × ℝ → Data X Y} {P : ℝ × ℝ → Readings}
    (h : ScatteringFrames k j D P) : Allowed k.reference :=
  reference_allowed k h.mass h.sign h.away

namespace ScatteringReadings
variable [∀ i, CompleteSpace (X i)] [CompleteSpace Y]
    {k : Labels ι} {j : ℕ} {e : V} {d : Data X Y} {r : Readings}

variable {data : ℝ × ℝ → Data X Y} {prob : ℝ × ℝ → Readings}

/-- The general A22 comparison identifies both quadratures. It is used
on the full readout before isolating any pole. -/
theorem frames (same : A22 prob) (h : ScatteringFrames k j data prob) :
    Scattering (j+1) k.weights (vec ∘ k.p) (decode (prob (0,0)) none)
      (fun a b => amplitude (prob (a,b))) := by
  apply SoftShell.scattering (X := X) (detected h.detected)
  · exact fun a b => Eventually.of_forall (congrFun (compare same (a,b) (0,0)).2)
  intro a b
  obtain ⟨B,hp,hq,hw,hh,obs,_⟩ := scattering_process
    (h.allowed.move rfl (a,b)) (h.run (a,b)).calibration
  exact ⟨_,B,hp.trans (funext fun i => ScalarExchange.vec_rotate a b (k.p i)),
    hq.trans ScalarExchange.light,hw,
    hh.trans (compare same (a,b) (0,0)).1,obs⟩

theorem invariant (same : A22 prob) (h : ScatteringFrames k j data prob) :
    Invariant (j+1) k.weights (vec ∘ k.p) qUp pol :=
  TreePoles.invariant (frames same h)
end ScatteringReadings
end
end Theory
