import math.MetricReadings
import math.WaveReadings
import physics.Axioms

/-! # The metric response and its generators

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Axioms WeakField VariationalResponse Forces Matrix Filter Topology Set

open MetricReadings

/-- A165. The decoder recovers a transformed reference drive. -/
def Axioms.A165 (D : Device) (p : Tests) (decode : ℝ → ℝ) : Prop :=
  ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
    decode (p false (L,k,h,t) (i,j)) = push L (change D k h t) i j

/-- A166. The same decoder recovers the drive in the new frame. -/
def Axioms.A166 (D : Device) (p : Tests) (decode : ℝ → ℝ) : Prop :=
  ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
    decode (p true (L,k,h,t) (i,j)) = change D (L *ᵥ k) (push L h) t i j

/-- A167. At nonzero momentum the drive is differentiable at zero amplitude. -/
def Axioms.A167 (D : Device) : Prop :=
  ∀ k, k ≠ 0 → DifferentiableAt ℝ (D k) 0

/-- A168. The response has five joint derivatives at the origin. -/
def Axioms.A168 (D : Device) : Prop :=
  ContDiffAt ℝ 5 (Function.uncurry D) (0,0)

/-- A169. On symmetric drives the skew response has at most quadratic size. -/
def Axioms.A169 (D : Device) : Prop :=
  ∀ k h, Sym h → ∀ i j, QuadraticError (fun t => skew i j (change D k h t))

/-- A170. On symmetric drives the flux imbalance has at most quadratic size. -/
def Axioms.A170 (D : Device) : Prop :=
  ∀ k h, Sym h → ∀ j, QuadraticError (fun t => MetricReadings.flux k j (change D k h t))

/-- A weak metric experiment. The two settings compare
a transformed measurement and a measurement in the transformed frame
using a common decoding of the two settings. The two balance tests
bound errors on finite drives, before taking a derivative. -/
structure Axioms.MetricExperiment (D : Device) (p : Tests) : Prop where
  drive : Axioms.A167 D
  smooth : Axioms.A168 D
  calibrated : ∃ decode, Axioms.A165 D p decode ∧ Axioms.A166 D p decode
  order : Axioms.A169 D
  balance : Axioms.A170 D

theorem MetricReadings.calibration_of_meter {D : Device} {p : Tests}
    (h : ∃ meter : ℝ → ℝ, Function.Injective meter ∧
    ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      p false (L,k,h,t) (i,j) = meter (push L (change D k h t) i j) ∧
      p true (L,k,h,t) (i,j) = meter (change D (L *ᵥ k) (push L h) t i j)) :
    ∃ decode, Axioms.A165 D p decode ∧ Axioms.A166 D p decode := by
  obtain ⟨meter,inj,read⟩ := h
  obtain ⟨decode,left⟩ := inj.hasLeftInverse
  refine ⟨decode,?_,?_⟩
  · intro L hl k h
    filter_upwards [read L hl k h] with t r i j
    rw [(r i j).1,left _]
  · intro L hl k h
    filter_upwards [read L hl k h] with t r i j
    rw [(r i j).2,left _]
end
end Theory
end

section
namespace Theory
noncomputable section
open Axioms WeakField MetricReadings VariationalResponse Forces
  GravitonMomentum MeasureTheory Set
open scoped InnerProductSpace

-- A171 Spectrum of a common packet clock
/-- Packet spectroscopy. The same generator resolves all packets.
Only time translations of each packet are calibrated. -/
def Axioms.A171 {G : Type*} (s : G → Set ℝ) (K : Symbol) : Prop :=
  ∃ g, WaveReadings.ClockSupport K (s g)
end
end Theory
end
