import math.CaptureReadings
import math.LocalizedEntropy
import math.ShellReadings
import math.StorageReadings
import physics.Axioms
import physics.ElectromagneticAxioms

/-! # Entropy flux, capture and storage

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Set Filter Topology MeasureTheory Real Axioms Shannon

open EntropyReadings

/-- A230. Individual logarithmic channel scores vary smoothly. -/
def Axioms.A230 {n : ℕ} (u : ℝ → Fin (n+1) → ℝ) : Prop :=
  ∀ i, ContDiff ℝ 1 (fun x => u x i)

/-- A231. The entropy flux uses a common affine calibration of the channel entropy. -/
def Axioms.A231 {n : ℕ} (s : ℝ → ℝ) (u : ℝ → Fin (n+1) → ℝ) (g b : ℝ) : Prop :=
  ∀ x, s x = g * shannon 1 (probabilities (u x)) + b

/-- A232. The measured deficit is the limit of scaled finite relative entropies. -/
def Axioms.A232 (d : ℝ) : Prop :=
  ∃ (p : ℕ → Probe) (u : ℕ → ℝ),
    Tendsto (fun n => exp (u n) * ((p n).cost - (p n).change)) atTop (𝓝 d)

/-- A233. The reference response per unit step tends to its calibrated value. -/
def Axioms.A233 (b : ℝ → ℝ) (k : ℝ) : Prop :=
  Tendsto b (𝓝[>] 0) (𝓝 k)

/-- The same deficit test is used on the initial cut, on interior steps,
for local production and along capture histories. -/
def Axioms.Response (s : ℝ → ℝ) (x k : ℝ) : Prop :=
  ∃ b : ℝ → ℝ, A233 b k ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), A232 (h*b h - (s (x+h) - s x))

theorem Axioms.Response.gaps {s : ℝ → ℝ} {x k : ℝ} (test : Response s x k) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 k) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), SealedReadings.productionTest (h*b h - (s (x+h) - s x)) := by
  obtain ⟨b,lim,probes⟩ := test
  exact ⟨b,lim,probes.mono fun _ h => (gap_iff _).mpr h⟩

structure Axioms.EntropyExperiment (s e : ℝ → ℝ) (θ G ℏ L : ℝ) : Prop where
  channels : ∃ (n : ℕ) (u : ℝ → Fin (n+1) → ℝ) (g b : ℝ),
    A230 u ∧ A231 s u g b
  cut : A232 (-θ / (4 * (G * ℏ)) - s 0)
  thin : ∀ x ∈ Ioo 0 L, Response s x (2 * π / ℏ * e x)
end
end Theory
end

section
namespace Theory
noncomputable section
open Set Real Spacelike MeasureTheory Axioms

open StorageReadings

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {D : Sweep (Measure.count (α := X))} {r : X → Set ℝ} {W : ℕ}

/-- A234. Each storage section lies on its measured ray segment. -/
def Axioms.A234 (D : Sweep (Measure.count (α := X))) (r : X → Set ℝ) : Prop :=
  ∀ y, r y ⊆ Icc 0 (D.L y)

/-- A235. Each storage section is measurable. -/
def Axioms.A235 (r : X → Set ℝ) : Prop :=
  ∀ y, MeasurableSet (r y)

/-- A236. The slice integral reports the entropy of a uniform tagged register. -/
def Axioms.A236 (D : Sweep (Measure.count (α := X))) (r : X → Set ℝ) (W : ℕ) : Prop :=
  ∃ R : Register W, D.regionEntropy r = entropy R

/-- A bounded measurable storage region and its joint register reading. -/
structure Axioms.StorageExperiment (D : Sweep (Measure.count (α := X)))
    (r : X → Set ℝ) (W : ℕ) : Prop where
  bounded : Axioms.A234 D r
  measurable : Axioms.A235 r
  read : Axioms.A236 D r W
end
end Theory
end

section
namespace Theory
noncomputable section
open Real MeasureTheory Filter Topology Set Axioms AreaCapacity EntropyReadings

/-- Apply the reference response test to the inverse horizon temperature. -/
def Axioms.CaptureExperiment (R : Region) (G ℏ : ℝ) : Prop :=
  ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M,
    Response p.entropy m (hawking G ℏ m)⁻¹
end
end Theory
end

section
namespace Theory
noncomputable section
open Real Set Axioms AreaCapacity Shannon

open ShellReadings

open scoped NNReal

/-- A237. The loading history is available in the region. -/
def Axioms.A237 (R : Region) {m : ℝ≥0} (p : Transfer m) : Prop :=
  R.available m p

/-- A238. The loaded horizon fits the area budget. -/
def Axioms.A238 (G A : ℝ) (m : ℝ≥0) : Prop :=
  Scales.area G 1 m ≤ A

/-- A239. Loading transfers the entropy of the complete uniform record. -/
def Axioms.A239 (W : ℕ) {m : ℝ≥0} (p : Transfer m) : Prop :=
  p.net = log W

/-- Use the same mass and transfer for each observation of a code. -/
def Axioms.ShellExperiment (R : Region) (G A : ℝ) : Prop :=
  ∀ W, R.reads W → 0 < W → ∃ (m : ℝ≥0) (p : Transfer m),
    A237 R p ∧ A238 G A m ∧ A239 W p
end
end Theory
end
