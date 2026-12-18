import math.LehmannReadings
import math.MassBins
import physics.Axioms

/-! # Mass and energy measurements

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Set Axioms
open scoped ENNReal

/-- A61. Disjoint spectral bins have countably additive counts. -/
def Axioms.A61 (N : Set ℝ → ℝ≥0∞) : Prop :=
  BinCounts.Additive N

/-- A62. Compact spectral windows have finite counts. -/
def Axioms.A62 (N : Set ℝ → ℝ≥0∞) : Prop :=
  ∀ K, IsCompact K → N K < ∞

/-- A63. The counter records no negative squared mass. -/
def Axioms.A63 (N : Set ℝ → ℝ≥0∞) : Prop :=
  N (Iio 0) = 0

/-- Local finiteness and spectral support concern the actual counter.
An empty selection has count zero by finite additivity. -/
structure Axioms.MassCounter (N : Set ℝ → ℝ≥0∞) : Prop where
  additive : Axioms.A61 N
  finite : Axioms.A62 N
  negative : Axioms.A63 N

/-- The finite splitting and exhaustion tests follow from countable additivity. -/
theorem Axioms.MassCounter.toRefinement {N : Set ℝ → ℝ≥0∞} (c : MassCounter N) : BinCounts.Refinement N :=
  BinCounts.of_additive (c.finite ∅ isCompact_empty) c.additive
end
end Theory
end

section
namespace Theory
noncomputable section
open MeasureTheory Set Axioms SpinFrame WightmanDomain GramCompletion
  TranslationAlgebra ConnectedSpectrum
open scoped ENNReal

/-- A64. Spectral amplitudes are measurable. -/
def Axioms.A64 {T : Type*} (a : T → Four → ℂ) : Prop :=
  ∀ f, Measurable (a f)

/-- A65. The excitation counter respects constant lower comparisons. -/
def Axioms.A65 {T : Type*} (N : Set ℝ → ℝ≥0∞) (a : T → Four → ℂ)
    (ν : T → Measure Four) : Prop :=
  ∀ f U, MeasurableSet U → ∀ s, MeasurableSet s → ∀ c,
    (∀ x ∈ s, c ≤ LehmannReadings.rate (a f) U x) →
      c * N s ≤ LehmannReadings.inBin (ν f) U s

/-- A66. The excitation counter respects constant upper comparisons. -/
def Axioms.A66 {T : Type*} (N : Set ℝ → ℝ≥0∞) (a : T → Four → ℂ)
    (ν : T → Measure Four) : Prop :=
  ∀ f U, MeasurableSet U → ∀ s, MeasurableSet s → ∀ c,
    (∀ x ∈ s, LehmannReadings.rate (a f) U x ≤ c) →
      LehmannReadings.inBin (ν f) U s ≤ c * N s

/-- These are two inequalities for each bin and constant comparator.
The first meter measures the vacuum-subtracted excitation. -/
structure Axioms.SpectralScan {T : Type*} (N : Set ℝ → ℝ≥0∞)
    (a : T → Four → ℂ) (ν : T → Measure Four) : Prop where
  measurable : Axioms.A64 a
  lower : Axioms.A65 N a ν
  upper : Axioms.A66 N a ν

theorem Axioms.SpectralScan.bins {T : Type*} {N : Set ℝ → ℝ≥0∞}
    {a : T → Four → ℂ} {ν : T → Measure Four} (h : SpectralScan N a ν) (f : T)
    (U : Set Four) (hU : MeasurableSet U) :
    MassBins.Bracket N (LehmannReadings.inBin (ν f) U) (LehmannReadings.rate (a f) U) :=
  ⟨h.lower f U hU,h.upper f U hU⟩
end
end Theory
end
