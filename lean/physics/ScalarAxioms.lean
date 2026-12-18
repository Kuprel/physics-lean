import math.ScalarPatches
import math.SliceReadings
import math.WedgeReadings
import physics.Axioms

/-! # Scalar field experiments

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation WeylVacuum
  MeasureTheory Axioms
open scoped Real ComplexConjugate ComplexOrder

/-- A97. A polynomial weight makes the scalar packet measure integrable. -/
def Axioms.A97 (μ : Measure X) : Prop :=
  ∃ n : ℕ, Integrable (weight n) μ

/-- A98. Scalar intensity is the integrated squared amplitude. -/
def Axioms.A98 (μ : Measure X) (read : (X → ℝ) → ℝ) : Prop :=
  ∀ f, Continuous f → HasCompactSupport f → read f = ∫ p, (f p)^2 ∂μ

/-- A99. Boosts preserve scalar intensity. -/
def Axioms.A99 (read : (X → ℝ) → ℝ) : Prop :=
  ∀ s f, Continuous f → HasCompactSupport f → read (f ∘ boost s) = read f

/-- A100. A transverse half turn preserves scalar intensity. -/
def Axioms.A100 (read : (X → ℝ) → ℝ) : Prop :=
  ∀ f, Continuous f → HasCompactSupport f → read (f ∘ transverse) = read f

/-- Equal intensity for each boosted pulse and each transverse half turn.
The gain of the detector is the same in these tests. -/
structure Axioms.ScalarIntensity (μ : Measure X) (read : (X → ℝ) → ℝ) : Prop where
  budget : Axioms.A97 μ
  intensity : Axioms.A98 μ read
  boosted : Axioms.A99 read
  turned : Axioms.A100 read
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics HaagRigidity Axioms
open scoped InnerProductSpace

variable {T R Q : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup Q] [Module ℝ Q] {m : ℝ}

open SliceReadings

-- A101 Spanning property of the time slice sources
def Axioms.A101 (P : Pulses T R Q) (m : ℝ) : Prop :=
  Submodule.span ℝ (Set.range (wave P m) ∪ Set.range P.value ∪ Set.range P.velocity) = ⊤

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Pulses T R Q}

/-- A102. Finite samples converge to the specified distant reading. -/
def Axioms.A102 (G : Grid) (f : Four → ℂ) (y : ℂ) : Prop :=
  Tendsto (sample G f) atTop (𝓝 y)

/-- A103. The sampling grid resolves the integrand almost everywhere. -/
def Axioms.A103 (G : Grid) (f : Four → ℂ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun n => row G f n x) atTop (𝓝 (f x))

/-- A104. One integrable envelope dominates all samples. -/
def Axioms.A104 (G : Grid) (f : Four → ℂ) : Prop :=
  ∃ b, Integrable b μ ∧ ∀ n, ∀ᵐ x ∂μ, ‖row G f n x‖ ≤ b x

structure Axioms.DistantSamples (G : Grid) (f : Four → ℂ) (y : ℂ) : Prop where
  limit : Axioms.A102 G f y
  resolved : Axioms.A103 G f
  bound : Axioms.A104 G f
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Set Topology MeasureTheory Axioms SchwarzschildPackets
open scoped Real ContDiff

open ScalarPatches
variable {R : ℝ} {o : Event}

/-- A105. Finiteness of the regulated term. Finiteness of the
smooth term follows separately from compact supports. -/
def Axioms.A105 (L : Lens R o) : Prop :=
  ∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    ∀ n, Integrable (amplitude f g (regulated L (size n))) ((measure R).prod (measure R))

/-- A106. The same remainder describes every pair of test functions. -/
def Axioms.A106 (L : Lens R o) (a : Levels) : Prop :=
  ∀ f g : Test, tsupport f ⊆ L.box → tsupport g ⊆ L.box →
    Tendsto (fun n => a n f g - smear R f g (regulated L (size n))) atTop
      (𝓝 (smear R f g L.H))

/-- A107. Localized samples at a timelike pair test the pointwise residual. -/
def Axioms.A107 (L : Lens R o) (a : Levels) : Prop :=
  ∀ p ∈ L.box, physical p → ∀ q ∈ L.box, physical q → L.σ (p,q) < 0 →
    ∀ n, ∃ f g : Test, localized R p n f ∧ localized R q n g ∧ ∀ᶠ k in atTop,
      dist (a k f g - pole L (p,q)) (L.H (p,q)) ≤ size n

/-- All three readings use a common local lens. -/
structure Axioms.PatchCalibration (L : Lens R o) (a : Levels) : Prop where
  regulator : Axioms.A105 L
  residual : Axioms.A106 L a
  points : Axioms.A107 L a

def Axioms.PatchCoverage (R : ℝ) (a : Levels) : Prop :=
  ∀ o, physical o → ∃ L : Lens R o, PatchCalibration L a
end
end Theory
end
