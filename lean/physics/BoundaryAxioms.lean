import math.BoundaryCutoffs
import math.ReplicaResponse
import physics.Axioms

/-! # Boundary spectra and replica data

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Filter Topology Real ModularSpectrum Axioms

open BoundaryReadings

/-- A276. Left plane weights are nonnegative. -/
def Axioms.A276 {ι : Type*} (T : Data ι) : Prop :=
  ∀ i, 0 ≤ T.h i

/-- A277. Right plane weights are nonnegative. -/
def Axioms.A277 {ι : Type*} (T : Data ι) : Prop :=
  ∀ i, 0 ≤ T.hbar i

/-- A278. The total scaling dimension of the plane vacuum vanishes. -/
def Axioms.A278 {ι : Type*} (T : Data ι) : Prop :=
  T.h T.vac + T.hbar T.vac = 0

/-- A279. Left cylinder energies match the exponential coordinate response. -/
def Axioms.A279 {ι : Type*} (c : ℝ) (T : Data ι) : Prop :=
  ∀ i, T.left i = stress c (T.h i) Real.exp 0

/-- A280. Right cylinder energies match the exponential coordinate response. -/
def Axioms.A280 {ι : Type*} (c : ℝ) (T : Data ι) : Prop :=
  ∀ i, T.right i = stress c (T.hbar i) Real.exp 0

/-- A281. One regulator cell obeys the quarter-turn cycle identity. -/
def Axioms.A281 {ι : Type*} (T : Data ι) : Prop :=
  ∀ n, localRule (T.W n)

/-- A282. Finite lattices and finite spectral sums agree as their cutoffs grow
independently. -/
def Axioms.A282 {ι : Type*} (T : Data ι) : Prop :=
  ∀ b d : ℂ, 0 < b.re → 0 < d.re → regularization T b d

/-- Plane vacuum, local anomalous stress response, convergence of
thermal traces and rotation of a single cell in the regulator. -/
structure Axioms.CylinderExperiment {ι : Type*} (c : ℝ) (T : Data ι) : Prop where
  leftWeight : Axioms.A276 T
  rightWeight : Axioms.A277 T
  vacuum : Axioms.A278 T
  leftResponse : Axioms.A279 c T
  rightResponse : Axioms.A280 c T
  cell : Axioms.A281 T
  regulate : Axioms.A282 T
end
end Theory
end

section
namespace Theory
noncomputable section
open Filter Topology Real Set Axioms Shannon

/-- A283. The normalized boundary action agrees locally with bulk plus angular work. -/
def Axioms.A283 {N : ℕ} (u : Fin (N+1) → ℝ) (G ℏ : ℝ) (bulk curve : ℝ → ℝ) : Prop :=
  ReplicaReadings.action (EntropyReadings.probabilities u) =ᶠ[𝓝 1]
    fun n => bulk n + ReplicaReadings.angle n * curve n / (8*π*G*ℏ)

/-- A284. The first-order odd part of the bulk response vanishes. -/
def Axioms.A284 (bulk : ℝ → ℝ) : Prop :=
  Tendsto (fun t => t⁻¹ * (bulk (1+t) - bulk (1-t))) (𝓝[≠] 0) (𝓝 0)

/-- A285. The measured seam length is continuous at replica number one. -/
def Axioms.A285 (curve : ℝ → ℝ) : Prop :=
  ContinuousAt curve 1

/-- A286. The reference length is among the admissible lengths. -/
def Axioms.A286 (curve : ℝ → ℝ) (lengths : Set ℝ) : Prop :=
  curve 1 ∈ lengths

/-- A287. No admissible length beats the reference at arbitrarily fine resolution. -/
def Axioms.A287 (curve : ℝ → ℝ) (lengths : Set ℝ) : Prop :=
  ∀ s ∈ lengths, ∀ ε : ℝ, 0 < ε → curve 1 ≤ s + ε

/-- Logarithmic scores refer only to the nonempty support. The bulk and
boundary calculations are compared locally near replica number one. -/
structure Axioms.ReplicaExperiment {N : ℕ} (u : Fin (N+1) → ℝ) (G ℏ : ℝ)
    (bulk curve : ℝ → ℝ) (lengths : Set ℝ) : Prop where
  seam : Axioms.A283 u G ℏ bulk curve
  reversal : Axioms.A284 bulk
  continuous : Axioms.A285 curve
  member : Axioms.A286 curve lengths
  compare : Axioms.A287 curve lengths
end
end Theory
end
