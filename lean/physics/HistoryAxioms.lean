import math.HistoryReadings
import math.InteriorReadings
import math.StationaryVacuum
import physics.Axioms

/-! # Limits of laboratory histories

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Filter Topology MeasureTheory Axioms LaboratoryLimit LocalVacuum
  QuantumTheory HistoryStatistics

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [AddCommGroup F] [Module ℂ F]
  {systems : ℕ → StateCount.System}

open HistoryReadings

-- A67 Cauchy convergence of the measured refinements
/-- Uniformly fine resolutions of the same observable give Cauchy
readings. A summable error budget is one sufficient way to check this. -/
def Axioms.A67 (read : A → ℕ → ℂ) : Prop :=
  ∀ a, CauchySeq (read a)

/-- A68. Finite counts on bounded closed intervals. -/
def Axioms.A68 (μ : Measure ℝ) : Prop := IsFiniteMeasureOnCompacts μ

/-- A69. Absolute first moment of the complex spectral weight. -/
def Axioms.A69 (μ : Measure ℝ) (w : ℝ → ℂ) : Prop :=
  Integrable (fun p => ‖w p‖ * |p|) μ

/-- A70. Energy of each compact window is a measured sample. -/
def Axioms.A70 (samples : Set ℝ) (μ : Measure ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → (∫ p in K, p ∂μ) ∈ samples

/-- A71. Limit of the band-limited clock measurements. -/
def Axioms.A71 (f : ℝ → ℂ) (μ : Measure ℝ) (w : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
    w p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 (f t))

/-- Counts and weights refer to one experiment. Integrability of a
representing weight follows from the moment and limit conditions. -/
def Axioms.FrequencyWindows (samples : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (μ : Measure ℝ) (w : ℝ → ℂ), Axioms.A68 μ ∧ Axioms.A69 μ w ∧
    Axioms.A70 samples μ ∧ Axioms.A71 f μ w
end
end Theory
end

section
namespace Theory
noncomputable section
open TranslationSpectrum LocalVacuumCyclicity CyclicIsometry Axioms
open scoped InnerProductSpace

variable {P H B I J K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Data P H} {d : B → StrongDual ℝ P} {A : I → H →L[ℂ] H}
  {localOps : J → H →L[ℂ] H} {lab : K → H →L[ℂ] H} {Ω : H}

/-- A72. A source can be implemented with positive operational margin. -/
def Axioms.A72 (A : I → H →L[ℂ] H) (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop :=
  ∀ i, ∃ j, localOps j = A i ∧ 0 < room j

/-- A73. Composition can preserve the smaller operational margin. -/
def Axioms.A73 (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop :=
  ∀ j k, ∃ l, localOps l = (localOps j).comp (localOps k) ∧
  min (room j) (room k) ≤ room l

/-- A74. Translation by an available duration costs at most that much margin. -/
def Axioms.A74 (D : Data P H) (d : B → StrongDual ℝ P) (localOps : J → H →L[ℂ] H)
    (room : J → ℝ) : Prop :=
  ∀ j b (t : ℝ), |t| < room j → ∃ k, room j - |t| ≤ room k ∧
  ∀ v, D.T (t • d b) (localOps j v) = localOps k (D.T (t • d b) v)

/-- Each interior source can be followed by another operation. The
available margin is measured in units of travel along the clock axes. -/
structure Axioms.InteriorSources (D : Data P H) (d : B → StrongDual ℝ P)
    (A : I → H →L[ℂ] H) (localOps : J → H →L[ℂ] H) (room : J → ℝ) : Prop where
  source : Axioms.A72 A localOps room
  combine : Axioms.A73 localOps room
  transport : Axioms.A74 D d localOps room

/-- A75. The source alphabet includes an idle operation. -/
def Axioms.A75 (A : I → H →L[ℂ] H) : Prop :=
  ∃ i, A i = 1

/-- A76. Translated source words approximate the laboratory on its reference vector. -/
def Axioms.A76 (D : Data P H) (d : B → StrongDual ℝ P) (A : I → H →L[ℂ] H)
    (lab : K → H →L[ℂ] H) (Ω : H) : Prop :=
  ∀ k, lab k Ω ∈ (Submodule.span ℂ
  (Set.range (fun w => InteriorReadings.run D d A w Ω))).topologicalClosure

/-- The global experiment includes the identity switch. Approximation by
translated interior sources is required on the reference vector only. -/
structure Axioms.SourceApproximation (D : Data P H) (d : B → StrongDual ℝ P)
    (A : I → H →L[ℂ] H) (lab : K → H →L[ℂ] H) (Ω : H) : Prop where
  idle : Axioms.A75 A
  dense : Axioms.A76 D d A lab Ω

/-- A77. The reference preparation has positive weight at joint zero energy. -/
def Axioms.A77 (D : Data P H) (d : B → StrongDual ℝ P) (x : H) : Prop :=
  0 < D.μ x (zeroBand d)
end
end Theory
end
