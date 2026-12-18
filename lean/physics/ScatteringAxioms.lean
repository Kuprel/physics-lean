import math.ScatteringReadings
import physics.Axioms

/-! # Scattering in transformed frames

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Filter Topology Axioms SoftShell TreePoles Emission HigherSpin ScatteringReadings
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Forces QEDScattering
open scoped NNReal

/-- A108. The external momenta lie on the specified mass shells. -/
def Axioms.A108 (k : Labels ι) : Prop :=
  ∀ i, minkowski (k.p i) (k.p i) = -(k.m i)^2

/-- A109. Each external leg has an incoming or outgoing sign. -/
def Axioms.A109 (k : Labels ι) : Prop :=
  ∀ i, k.s i = 1 ∨ k.s i = -1

/-- A110. External momenta are transverse to the chosen null hyperplane. -/
def Axioms.A110 (k : Labels ι) : Prop :=
  ∀ i, minkowski (k.p i) Gauge.q ≠ 0

/-- A111. One hard event differs from the no-signal reading. -/
def Axioms.A111 (r : Readings) : Prop :=
  ∃ b, r none b ≠ 1/2

/-- A112. The external kinetic operators are differentiable at zero. -/
def Axioms.A112 (d : Data X Y) : Prop :=
  ∀ i, DifferentiableAt ℝ (d.D i) 0

/-- A113. The selected output vanishes on the unshifted kinetic range. -/
def Axioms.A113 (d : Data X Y) : Prop :=
  ∀ i x, d.P i (d.D i 0 x) = 0

/-- A114. Each preparation extends continuously along its mass shell. -/
def Axioms.A114 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ i, ∃ U : Four → X i, ContinuousAt U 0 ∧ U 0 = d.u i ∧
      ∀ᶠ l in 𝓝 0, minkowski (k.p i + l) (k.p i + l) = minkowski (k.p i) (k.p i) →
        d.D i l (U l) = 0

/-- A115. The external kinetic operator is twice smooth on the measured ray. -/
def Axioms.A115 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ i, ContDiffAt ℝ 2 (fun t : ℝ => d.D i (t • k.s i • k.q)) 0

/-- A116. The probe has a positive sensitivity bound. -/
def Axioms.A116 {W : Type*} [inst : NormedAddCommGroup W] (probe : ℝ → W → W) : Prop :=
  ∃ K : ℝ≥0, ∀ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖x‖ ≤ K * ‖probe h x‖

/-- A117. A probe correction can halve the error at any target. -/
def Axioms.A117 {W : Type*} [inst : NormedAddCommGroup W] (probe : ℝ → W → W) : Prop :=
  ∀ w, ∃ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖w - probe h x‖ ≤ ‖w‖ / 2

/-- A118. The longitudinal readings are continuous at zero transfer. -/
def Axioms.A118 (d : Data X Y) : Prop :=
  ∀ i a, ContinuousAt (fun l => d.J i l (vec a)) 0

/-- A119. The longitudinal current satisfies the measured Ward relation. -/
def Axioms.A119 (k : Labels ι) (j : ℕ) (d : Data X Y) : Prop :=
  ∀ i, ∃ ρ : Four → X i, ContinuousAt ρ 0 ∧
      ρ 0 = (k.g i * mink (vec (k.p i)) pol ^ j) • d.u i ∧
      ∀ᶠ l in 𝓝 0, d.J i l (vec l) = d.D i l (ρ l)

/-- A120. The polarized source is differentiable at zero transfer. -/
def Axioms.A120 (d : Data X Y) : Prop :=
  ∀ i, DifferentiableAt ℝ (fun a => d.J i a pol) 0

/-- A121. The measured branch solves the internal equation locally. -/
def Axioms.A121 (d : Data X Y) : Prop :=
  ∀ᶠ a in 𝓝 (0,0,d.u), d.F (a,d.branch a) = 0

/-- A122. The measured branch is continuous at the reference input. -/
def Axioms.A122 (d : Data X Y) : Prop :=
  ContinuousAt d.branch (0,0,d.u)

/-- A123. The internal equation is twice smooth at the reference point. -/
def Axioms.A123 (d : Data X Y) : Prop :=
  ContDiffAt ℝ 2 d.F ((0,0,d.u),d.branch (0,0,d.u))

/-- A124. The detector is twice smooth at the reference point. -/
def Axioms.A124 (d : Data X Y) : Prop :=
  ContDiffAt ℝ 2 d.read ((0,0,d.u),d.branch (0,0,d.u))

/-- A125. Undriven calibration agrees with the hard multilinear amplitude. -/
def Axioms.A125 (d : Data X Y) : Prop :=
  ∀ᶠ u in 𝓝 d.u, d.value (0,0,u) = d.H u

/-- A126. The two hard-event readings decode to the reference value. -/
def Axioms.A126 (d : Data X Y) (r : Readings) : Prop :=
  decode r none = d.value (0,0,d.u)

/-- A127. The trial starts at the measured external state. -/
def Axioms.A127 (d : Data X Y) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), d.trial t 0 = d.u

/-- A128. The small-drive kinetic residual tends to the source. -/
def Axioms.A128 (k : Labels ι) (d : Data X Y) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      Tendsto (fun z : ℝ => z⁻¹ • d.D i (t • k.s i • k.q) (d.trial t z i - d.u i))
        (𝓝[≠] 0) (𝓝 (d.J i (t • k.s i • k.q) pol))

/-- A129. The reported response agrees locally with the driven trial. -/
def Axioms.A129 (d : Data X Y) (r : Readings) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), output r t =ᶠ[𝓝 0] fun z => d.value (t,z,d.trial t z)

/-- One experimental run. The same two probe properties apply to each
external frequency sweep and to the internal perturbation. -/
structure Axioms.ScatteringRun (k : Labels ι) (j : ℕ) (d : Data X Y) (r : Readings) : Prop where
  smooth : Axioms.A112 d
  annihilate : Axioms.A113 d
  states : Axioms.A114 k d
  ray : Axioms.A115 k d
  lineBound : ∀ i, Axioms.A116 (sweep (d.D i) (d.P i) (k.s i • k.q))
  lineCorrect : ∀ i, Axioms.A117 (sweep (d.D i) (d.P i) (k.s i • k.q))
  regular : Axioms.A118 d
  longitudinal : Axioms.A119 k j d
  smoothSource : Axioms.A120 d
  equilibrium : Axioms.A121 d
  follows : Axioms.A122 d
  equation : Axioms.A123 d
  detector : Axioms.A124 d
  insideBound : Axioms.A116 (kick d.F (0,0,d.u) (d.branch (0,0,d.u)))
  insideCorrect : Axioms.A117 (kick d.F (0,0,d.u) (d.branch (0,0,d.u)))
  baseline : Axioms.A125 d
  hard : Axioms.A126 d r
  initial : Axioms.A127 d
  response : Axioms.A128 k d
  output : Axioms.A129 d r

/-- The reference direction is fixed by the experiment coordinates.
Its null norm is a theorem. Only the reference hard event must be seen. -/
structure Axioms.ScatteringFrames (k : Labels ι) (j : ℕ)
    (d : ℝ × ℝ → Data X Y) (r : ℝ × ℝ → Readings) : Prop where
  mass : Axioms.A108 k
  sign : Axioms.A109 k
  away : Axioms.A110 k
  detected : Axioms.A111 (r (0,0))
  run : ∀ f, ScatteringRun (k.reference.move f) j (d f) (r f)
end
end Theory
end
