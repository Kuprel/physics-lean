import math.SpectralBudgets
import math.ComponentReadings
import math.PairReadings
import physics.Axioms

/-! # Field components and paired pulses

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Filter Topology MeasureTheory Axioms LaboratoryLimit LocalVacuum
  HistoryReadings LorentzSpectrum ObserverSpectrum
open scoped ComplexConjugate

variable {A ι F E : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Lab A ι F} {n : ℕ}

open ComponentReadings (up down indices)

/-- A78. Source operators distinguish component labels. -/
def Axioms.A78 (L : Lab A ι F) : Prop :=
  Function.Injective L.source

/-- A79. Reversal of a smearing is involutive. -/
def Axioms.A79 (P : ComponentReadings.Panel ι F E n) : Prop :=
  Function.Involutive P.reverse

/-- A80. Taking the adjoint reverses a smeared source. -/
def Axioms.A80 (L : Lab A ι F) (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, star (L.source i f) = L.source (P.adj i) (P.reverse f)

/-- A81. Adjunction preserves the multiset of free and paired indices. -/
def Axioms.A81 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, (indices P (P.adj i)).Perm (indices P i)

/-- A82. The measured momentum distribution has polynomial growth. -/
def Axioms.A82 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, SpectralBudgets.Growth (P.μ i)

/-- A83. Squared packet norm gives the integrated intensity. -/
def Axioms.A83 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, Continuous f → HasCompactSupport f → ‖P.state i f‖^2 = ∫ p, (f p)^2 ∂P.μ i

/-- A84. Component boosts preserve squared norm. -/
def Axioms.A84 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i x v, ‖P.boost i x v‖^2 = ‖v‖^2

/-- A85. Boost transport has the stated component gain. -/
def Axioms.A85 (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i x, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
  P.state i (f ∘ change x) = Real.sqrt (x^(up P i)/x^(down P i)) • P.boost i x (P.state i f)

/-- A86. A component silent on the vacuum has finite bin integrals. -/
def Axioms.A86 (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i, (∀ v, z.ket (L.source i v) = 0) → ∀ f (k : ℕ), IntegrableOn (fun p => ‖P.fourier f p‖^2)
  (Metric.closedBall 0 (k:ℝ)) (P.μ i)

/-- A87. Increasing momentum bins recover the measured second moment. -/
def Axioms.A87 (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop :=
  ∀ i f, Tendsto (fun k : ℕ =>
  ∫ p in Metric.closedBall 0 (k:ℝ), ‖P.fourier f p‖^2 ∂P.μ i) atTop
  (𝓝 (z.mean (star (L.source i f) * L.source i f)).re)

structure Axioms.ComponentMeasurements (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) : Prop where
  distinguish : Axioms.A78 L
  flip : Axioms.A79 P
  reversal : Axioms.A80 L P
  perm : Axioms.A81 P
  budget : Axioms.A82 P
  intensity : Axioms.A83 P
  preserve : Axioms.A84 P
  calibrated : Axioms.A85 P
  finiteBin : Axioms.A86 L z P
  read : Axioms.A87 L z P

/-- A88. A nonzero component response can be measured. -/
def Axioms.A88 (L : Lab A ι F) (z : State A) (i : ι) : Prop :=
  ∃ f, 0 < (z.mean (star (L.source i f) * L.source i f)).re

/-- A89. Longitudinal calibration of the pair of meters. -/
def Axioms.A89 (J : SpacelikeSmearing.Test) (l r : SpectralBoost.Mom → ℂ) : Prop :=
  ∀ p, conj (l p) * r p = ∫ x, SpacelikeSmearing.wave 1 0 p x ∂J.σ

/-- A90. Real smearing of a probe. -/
def Axioms.A90 (P : ComponentReadings.Panel ι F E n) (f : F) : Prop := P.reverse f = f

/-- A91. Separation is checked on each pair of support points. -/
def Axioms.A91 (L : Lab A ι F) (f g : F) : Prop :=
  ∀ x ∈ L.support f, ∀ y ∈ L.support g,
    SpacelikeSmearing.box (y.2-x.2+(y.1-x.1), y.2-x.2-(y.1-x.1))

/-- A92. A single probe contributes half the Gaussian exponent. -/
def Axioms.A92 (P : ComponentReadings.Panel ι F E n) (i : ι)
    (k : ℕ) (f : F) (l : SpectralBoost.Mom → ℂ) : Prop :=
  ∀ p : Four,
    let a := (1/((k:ℝ)+1)) • p.2
    let b := axis (up P i) (down P i) p
    P.fourier f p = (Real.exp (-‖a‖^2/2) : ℝ) * l b

/-- The same pair of probes satisfies the local tests at each resolution. -/
def Axioms.SpacelikeProbes (L : Lab A ι F) (z : State A)
    (P : ComponentReadings.Panel ι F E n) (i : ι) : Prop :=
  Axioms.A88 L z i ∧
  ∃ (J : SpacelikeSmearing.Test) (l r : SpectralBoost.Mom → ℂ),
    Axioms.A89 J l r ∧ ∀ k : ℕ, ∃ f g,
      Axioms.A90 P f ∧ Axioms.A90 P g ∧ Axioms.A91 L f g ∧
      Axioms.A92 P i k f l ∧ Axioms.A92 P i k g r
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Asymptotics Axioms TensorProduct PulseStatistics LocalPairs
  LabInterference ObserverSpectrum LaboratoryLimit LocalVacuum
  QuantumTheory QubitFromModel

variable {ι F H Frame Link : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {φ : InteractingStatistics.Field ι F H n}
    {ops : F → F → Gates (H ⊗[ℂ] H)}
    {S : FieldLocality.Experiment Frame (F × F) Link}

/-- A93. Paired pulse controls preserve inner products. -/
def Axioms.A93 (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ f g, ∀ U ∈ ops f g, ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y

/-- A94. A paired scan resolves the difference of the two insertions. -/
def Axioms.A94 (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ i j f g,
  let A := pair φ i j f g
  let B := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
  PairReadings.quadratic (ops f g) (A-B)

/-- A95. A paired scan resolves the phase-shifted sum of the two insertions. -/
def Axioms.A95 (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop :=
  ∀ i j f g,
  let A := pair φ i j f g
  let B := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
  PairReadings.quadratic (ops f g) (Complex.I • (A+B))

structure Axioms.PulseComparisons (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop where
  overlap : Axioms.A93 ops
  difference : Axioms.A94 φ ops
  sum : Axioms.A95 φ ops

/-- A96. A bound on the difference suffices. Separate time and distance
estimates imply this by subtraction. An inactive port may have negative duration. -/
def Axioms.A96 (S : FieldLocality.Experiment Frame (F × F) Link)
    (supp : F → Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ f a g b, ∃ i, S.elapsed i (f,a) (g,b) < 0 ∨
    ∃ p ∈ supp f ∪ supp a, ∃ q ∈ supp g ∪ supp b,
      c * S.elapsed i (f,a) (g,b) - (S.gap i (f,a) (g,b) : ℝ) ≤
        |p.1 - q.1| - |p.2 - q.2|
end
end Theory
end
