import math.ScatteringProbes
import math.StaticExperiments
import math.ExchangeFrames

/-!
# Measuring soft scattering in local frames

Calibration supplies tests on the equations and two binary readings of the
experiment. Construct the regular process at the measured state and use
the original frame comparison on the two probabilities. No decomposition
into emissions or invariance of an individual diagram is required.
-/

namespace Theory.ScatteringReadings
noncomputable section
open Filter Topology SoftShell TreePoles Emission Forces QEDScattering

/-- Two binary probes in a shared normalization read the real and
imaginary parts. The hard run uses `none`. The setting `some (t,z)` sets frequency
and drive strength independently. -/
abbrev Readings := Option (ℝ × ℝ) → Bool → ℝ

def decode (r : Readings) (k : Option (ℝ × ℝ)) : ℂ :=
  ((2 * r k false - 1 : ℝ) : ℂ) + (2 * r k true - 1 : ℝ) * Complex.I

def output (r : Readings) (t z : ℝ) := decode r (some (t,z))
def amplitude (r : Readings) (t : ℝ) := deriv (output r t) 0

theorem detected {r : Readings} (h : ∃ b, r none b ≠ 1/2) : decode r none ≠ 0 := by
  intro zero
  obtain ⟨b,hb⟩ := h
  apply hb
  cases b
  · have re := congrArg Complex.re zero
    simp [decode] at re
    linarith
  · have im := congrArg Complex.im zero
    simp [decode] at im
    linarith

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Raw data for a finite collection of external particles. The number
of degrees of freedom per particle or in the internal system can be infinite. -/
structure Data (X : ι → Type*) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (Y : Type*) where
  u : ∀ i, X i
  D : ∀ i, Four → Op (X i)
  P : ∀ i, Op (X i)
  J : ∀ i, Four → V →L[ℂ] X i
  H : ContinuousMultilinearMap ℂ X ℂ
  F : Internal.Inputs X × Y → Y
  branch : Internal.Inputs X → Y
  read : Internal.Inputs X × Y → ℂ
  trial : ℝ → ℝ → ∀ i, X i

def Data.value (d : Data X Y) (a : Internal.Inputs X) := d.read (a,d.branch a)

/-- Momentum labels and couplings of the same particles in each run. -/
structure Labels (ι : Type*) where
  p : ι → Four
  q : Four
  m : ι → ℝ
  s : ι → ℝ
  g : ι → ℂ

structure Allowed (k : Labels ι) : Prop where
  null : minkowski k.q k.q = 0
  shell : ∀ i, minkowski (k.p i) (k.p i) = -(k.m i)^2
  sign : ∀ i, k.s i = 1 ∨ k.s i = -1
  away : ∀ i, minkowski (k.p i) k.q ≠ 0

/-- The chosen propagation axis is part of the coordinate convention. -/
def Labels.reference (k : Labels ι) : Labels ι := { k with q := Gauge.q }

omit [Fintype ι] in
theorem reference_allowed (k : Labels ι)
    (shell : ∀ i, minkowski (k.p i) (k.p i) = -(k.m i)^2)
    (sign : ∀ i, k.s i = 1 ∨ k.s i = -1)
    (away : ∀ i, minkowski (k.p i) Gauge.q ≠ 0) : Allowed k.reference :=
  ⟨by norm_num [Labels.reference,Gauge.q,minkowski_vec],shell,sign,away⟩

def Labels.move (k : Labels ι) (f : ℝ × ℝ) : Labels ι :=
  { k with p := fun i => ScalarExchange.rotate f.1 f.2 (k.p i) }

omit [Fintype ι] in
theorem Allowed.move {k : Labels ι} (h : Allowed k) (hq : k.q = Gauge.q) (f : ℝ × ℝ) :
    Allowed (k.move f) := by
  refine ⟨h.null,fun i => ?_,h.sign,fun i => ?_⟩
  · exact (ScalarExchange.isometry _ _ _ _).trans (h.shell i)
  have fixed : ScalarExchange.rotate f.1 f.2 k.q = k.q := by
    rw [hq]
    exact Gauge.shiftFrame_fixes_momentum _ _
  have dot := ScalarExchange.isometry f.1 f.2 (k.p i) k.q
  rw [fixed] at dot
  exact dot.trans_ne (h.away i)
end
end Theory.ScatteringReadings

namespace Theory.ScatteringReadings
noncomputable section
open Filter Topology SoftShell TreePoles Emission Forces QEDScattering HigherSpin
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Calibration at a single setting. The measurements on the singular
lines use the shell states and the response to a longitudinal insertion.
The drive is tested by taking differences in the *equations*, without
assuming a derivative for the measured state or the reported reading. -/
structure Calibration (k : Labels ι) (j : ℕ) (e : V) (d : Data X Y) (r : Readings) : Prop where
  shell : ∀ i, Shell (d.D i) (d.P i) (k.p i) (d.u i)
  ray : ∀ i, ContDiffAt ℝ 2 (fun t : ℝ => d.D i (t • k.s i • k.q)) 0
  line : ∀ i, Stable (sweep (d.D i) (d.P i) (k.s i • k.q))
  longitudinal : ∀ i, Ward (d.D i) (d.u i) (k.g i * mink (vec (k.p i)) e ^ j) (d.J i)
  smoothSource : ∀ i, DifferentiableAt ℝ (fun a => d.J i a e) 0
  equilibrium : ∀ᶠ a in 𝓝 (0,0,d.u), d.F (a,d.branch a) = 0
  follows : ContinuousAt d.branch (0,0,d.u)
  equation : ContDiffAt ℝ 2 d.F ((0,0,d.u),d.branch (0,0,d.u))
  detector : ContDiffAt ℝ 2 d.read ((0,0,d.u),d.branch (0,0,d.u))
  inside : Stable (kick d.F (0,0,d.u) (d.branch (0,0,d.u)))
  baseline : ∀ᶠ u in 𝓝 d.u, d.value (0,0,u) = d.H u
  hard : decode r none = d.value (0,0,d.u)
  drive : ∀ᶠ t in 𝓝[>] (0:ℝ), d.trial t 0 = d.u ∧
    (∀ i, Tendsto (fun z : ℝ => z⁻¹ • d.D i (t • k.s i • k.q) (d.trial t z i - d.u i))
      (𝓝[≠] 0) (𝓝 (d.J i (t • k.s i • k.q) e))) ∧
    output r t =ᶠ[𝓝 0] fun z => d.value (t,z,d.trial t z)

variable [∀ i, CompleteSpace (X i)] [CompleteSpace Y]
    {k : Labels ι} {j : ℕ} {e : V} {d : Data X Y} {r : Readings}

def Calibration.process (h : Calibration k j e d r) (a : Allowed k) : Process d.u j e where
  p := k.p
  q := k.q
  m i := k.m i
  s := k.s
  g := k.g
  null := a.null
  shell i := by rw [a.shell]; push_cast; ring
  sign := a.sign
  away := a.away
  leg i := {
    D := d.D i
    P := d.P i
    J := d.J i
    shell := h.shell i
    crossing := crossing (h.shell i) (h.line i)
    second := second (h.ray i)
    ward := h.longitudinal i
    source := by
      have hv := ((hasDerivAt_id' (0:ℝ)).smul_const (k.s i • k.q)).differentiableAt
      exact ((h.smoothSource i).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hv.hasDerivAt) (by simp)).differentiableAt
  }
  hard := (internal h.equilibrium.self_of_nhds h.equation h.inside).experiment
    h.follows rfl h.equilibrium d.read h.detector d.H h.baseline

theorem Calibration.realizes (h : Calibration k j e d r) (a : Allowed k) :
    (h.process a).Observed (amplitude r) ∧ (h.process a).hard.H d.u = decode r none :=
  ⟨observed (h.process a) d.trial (output r) h.drive,
    (h.hard.trans h.baseline.self_of_nhds).symm⟩
end
end Theory.ScatteringReadings

namespace Theory
noncomputable section
open Filter Topology SoftShell TreePoles Emission HigherSpin ScatteringReadings
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace ScatteringReadings
variable [∀ i, CompleteSpace (X i)] [CompleteSpace Y]
    {k : Labels ι} {j : ℕ} {e : V} {d : Data X Y} {r : Readings}

def Labels.weights (k : Labels ι) (i : ι) : ℂ := k.s i * k.g i

/-- Reconstruct a process from the measured state, original equations and actual readout.
The same device works for all small positive frequencies. -/
theorem scattering_process (a : Allowed k) (h : Calibration k j e d r) :
    ∃ B : Process d.u j e, B.P = vec ∘ k.p ∧ B.Q = vec k.q ∧ B.w = k.weights ∧
      B.hard.H d.u = decode r none ∧ B.Observed (amplitude r) ∧
      (∀ i, (B.leg i).D = d.D i ∧ (B.leg i).J = d.J i) ∧
      ∀ t z, B.hard.read t z = d.value (t,z) := by
  obtain ⟨obs,hard⟩ := h.realizes a
  exact ⟨h.process a,rfl,rfl,rfl,hard,obs,
    fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩

/-- External factorization directly for the observed phase response. -/
theorem factorization [DecidableEq ι] (a : Allowed k) (h : Calibration k j e d r) :
    ∃ B : Process d.u j e, B.P = vec ∘ k.p ∧ B.Q = vec k.q ∧ B.w = k.weights ∧
      B.hard.H d.u = decode r none ∧ B.Observed (amplitude r) ∧
      amplitude r =ᶠ[𝓝[>] (0:ℝ)] tree B.P B.Q B.S B.m B.N B.hard.internal := by
  obtain ⟨B,hp,hq,hw,hh,obs,_⟩ := scattering_process a h
  exact ⟨B,hp,hq,hw,hh,obs,obs.factorizes⟩

/-- The residue and the finite subleading limit refer to measured
quantities. The internal contribution may be nonzero. -/
theorem expansion (a : Allowed k) (h : Calibration k j e d r) :
    Expansion (amplitude r) (soft (j+1) k.weights (vec ∘ k.p) (vec k.q) e * decode r none) := by
  classical
  obtain ⟨B,hp,hq,hw,hh,obs,_⟩ := factorization a h
  rw [← hp, ← hq, ← hw, ← hh]
  exact obs.expansion

theorem remainder (a : Allowed k) (h : Calibration k j e d r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖amplitude r t - soft (j+1) k.weights (vec ∘ k.p) (vec k.q) e * decode r none / t‖ ≤ C :=
  (expansion a h).bounded

end ScatteringReadings
end
end Theory
