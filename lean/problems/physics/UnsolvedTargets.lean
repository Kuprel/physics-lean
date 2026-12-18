import problems.math.UnsolvedTargets
import math.AreaCapacity

/-!
# Physical problem statements

U23–U28 require observations, calibrated instruments or rules for
which preparations and measurements an observer can physically realize.
The registry links the open problems in `todo.txt` to their predicates.
A solution must derive the predictions from the model and justify the
regime where they apply.
-/

open Theory Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

/-! ## Areas and records -/

-- R.reads is obtained from the lab tests in the diamond.
def diamondBound (R : AreaCapacity.Region) (A G h : ℝ) : Prop :=
  0 < G → 0 < h → 0 ≤ A → ∀ w, 0 < w → R.reads w → Real.log w ≤ A / (4 * G * h)

-- R.available must be derived from the coupled evolution including radiation.
def capture (R : AreaCapacity.Region) (G M r : ℝ) : Prop :=
  0 < G → 0 < M → 2 * G * M < r → AreaCapacity.Capturable R G (4 * Real.pi * r^2)

-- Solved. Loss and total initial correlations are evaluated on finer partitions.
def correlatedBaths (loss corr : ℕ → ℝ) (G h m₀ M C D : ℝ) : Prop :=
  0 < G → 0 < h → 0 < m₀ → m₀ < M → (∀ n, corr n ≤ C) →
  Tendsto loss atTop (𝓝 D) → D ≤ 4 * Real.pi * G * (M^2 - m₀^2) / h + C

-- Refuted for a local reset in LocalResetCheck.local_target_fails. I is the classical mutual information of the actual decoder.
def imperfectDecoding (w : ℕ) (ε I ΔA G h : ℝ) : Prop :=
  let binary := -ε * Real.log ε - (1-ε) * Real.log (1-ε)
  2 ≤ w → ε ∈ Icc (0 : ℝ) 1 → 0 < G → 0 < h →
    Real.log w - binary - ε * Real.log ((w : ℝ)-1) ≤ I ∧ I ≤ ΔA / (4 * G * h)

-- s is area in units of 4 G ℏ. W counts operationally readable states.
def saturation (s : ℕ → ℝ) (W : ℕ → ℕ) : Prop :=
  Tendsto s atTop atTop ∧ (∀ n, 0 < W n ∧ Real.log (W n) ≤ s n) ∧
  Tendsto (fun n => Real.log (W n) / s n) atTop (𝓝 1)

-- U26. The readable code sizes are computed in the same expanding geometry.
-- U26 cosmological-horizon
def cosmologicalHorizon (reads : ℕ → Prop) (G h H : ℝ) : Prop :=
  0 < G → 0 < h → 0 < H → ∀ n, 0 < n → reads n → Real.log n ≤ Real.pi / (G * h * H^2)

/-! ## Measured inputs and fields -/

-- M p q contains just the models satisfying the physical premises and cone conditions.
def dimension (M : ℕ → ℕ → Type) : Prop :=
  ∀ p q, 0 < p → 0 < q → Nonempty (M p q) → p = 3 ∧ q = 1

-- M is the class of models using the common lab protocol. Time is in gap units.
def distinctModels {M : Type} (E : M → Fin 3 → ℝ) (prob : M → ℝ → ℝ) : Prop :=
  let ratio := fun m => (E m 2 - E m 0) / (E m 1 - E m 0)
  ∃ a b, StrictMono (E a) ∧ StrictMono (E b) ∧ ratio a ≠ ratio b ∧
    ∃ t : ℝ, 0 < t ∧ prob a t ≠ prob b t

-- U25. φ is arg det(Mu Md). The potential and dipole must come from the same theory.
-- U25 strong-cp
def strongCP (V : Mat (Fin 3)) (φ limit : ℝ) (potential dipole : ℝ → ℝ → ℝ) : Prop :=
  cpQuartet V ∧ ∀ θ, (∃ a, IsMinOn (potential θ) univ a) ∧
    ∀ a, IsMinOn (potential θ) univ a →
      (∃ k : ℤ, θ + φ + a = 2 * Real.pi * k) ∧ |dipole θ a| ≤ limit

-- U23. One pair (scalar mass, portal coupling) must fit all independently fixed data.
-- U23 scalar-dark-matter
def scalarMatter {n : ℕ} (allowed : Set (ℝ × ℝ)) (relic cross : ℝ × ℝ → ℝ)
    (power : ℝ × ℝ → Fin n → ℝ) (abundance : Set ℝ) (bands : Fin n → Set ℝ)
    (limit : ℝ → ℝ) : Prop :=
  ∃ p ∈ allowed, relic p ∈ abundance ∧ (∀ i, power p i ∈ bands i) ∧ cross p ≤ limit p.1

-- U24. η is the ratio predicted by evolving the coupled kinetic equations.
-- U24 heavy-neutrino-baryogenesis
def baryonAsymmetry {P : Type} (allowed : Set P) (η : P → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ p ∈ allowed, η p 0 = 0 ∧ ∃ x ∈ Icc lo hi, 0 < x ∧ Tendsto (η p) atTop (𝓝 x)

-- Classical null dust benchmark retained for CheckVacuumEnergy.lean.
def vacuumEnergy (H : ℝ → ℝ → ℝ) (response : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ 3 * h^2 ∈ Icc lo hi ∧
    ∀ shift, Tendsto (H shift) atTop (𝓝 h) ∧ response shift ≠ 0

-- U27. Derive the signed value Λeff, its estimate and the error bound at the
-- stated order independently of late-time acceleration data. The interval
-- [lo, hi] enters only in the comparison. See todo.txt for the physical inputs.
-- U27 cosmological-constant-prediction
def cosmologicalConstantPrediction (Λeff estimate error lo hi : ℝ) : Prop :=
  0 < lo ∧ 0 ≤ error ∧ |Λeff - estimate| ≤ error ∧
    Icc (estimate - error) (estimate + error) ⊆ Icc lo hi

-- U28. Observable tests for the cosmological constant problem in todo.txt.
-- Scheme ranges over equivalent regulator and threshold matching prescriptions.
-- After a constant shift, H gives the late-time rate and newton the weak-field
-- coupling of each ordinary massive body, both as functions of the cutoff.
-- Derive the estimate of Λ_eff and its error independently of the interval.
-- The quantum bounds, absence of retuning, conservation and cosmic history
-- must be established from the same theory as required in todo.txt.
-- U28 vacuum-energy-gravity
def cosmologicalConstant {Scheme Body : Type} [Nonempty Scheme] [Nonempty Body]
    (H : Scheme → ℝ → ℝ → ℝ) (newton : Scheme → ℝ → Body → ℝ → ℝ)
    (estimate error G lo hi : ℝ) : Prop :=
  0 < G ∧ ∃ h : ℝ, 0 < h ∧ cosmologicalConstantPrediction (3 * h^2) estimate error lo hi ∧
    ∀ scheme shift, Tendsto (H scheme shift) atTop (𝓝 h) ∧
      ∀ body, Tendsto (newton scheme shift body) atTop (𝓝 G)

end UnsolvedTargets
end
