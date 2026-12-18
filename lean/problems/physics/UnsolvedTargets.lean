import problems.math.UnsolvedTargets
import math.AreaCapacity
import math.Charges
import math.EvaporationStatement

/-!
# Physical problem statements

IDs U19–U30 follow the physical problems in `todo.txt`. These targets
refer to a particular theory, calibration, operational protocol, or
comparison with measured data. A solution has to construct the inputs
from the same physical model and justify the stated regime. Freely
choosing functions with the desired values does not establish the claim.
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

-- U25. Take 3L/(2G) ≥ 1. Modes are restricted to the common invariant domain. B and O act on boundary and bulk.
def virasoro {D : Type} [AddCommGroup D] [Module ℝ D] (modes : ℤ → D → D) (c : ℝ) : Prop :=
  ∀ m n : ℤ, ∀ v, modes m (modes n v) - modes n (modes m v) =
    ((m : ℝ) - n) • modes (m+n) v +
    (if m+n = 0 then (c / 12 * ((m : ℝ)^3 - m)) • v else 0)

-- U25 bulk-boundary-stress-matching
def boundaryCode {D H K : Type} [AddCommGroup D] [Module ℝ D]
    (L G : ℝ) (left right : ℤ → D → D)
    (wedge : Set (K → K)) (interval : Set (H → H)) (isometries : Set (K → H))
    (centralCharge : ℝ) : Prop :=
  centralCharge = 3 * L / (2 * G) ∧ virasoro left centralCharge ∧
  virasoro right centralCharge ∧ (∀ i j v, left i (right j v) = right j (left i v)) ∧
  ∃ V ∈ isometries, ∀ O ∈ wedge, ∃ B ∈ interval, ∀ x, B (V x) = V (O x)

-- U30. Use the two independently defined physical spaces at fixed N and matched couplings.
-- U30 exact-ads-cft
def duality {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {Obs Src : Type}
    (Ω : H) (ω : K) (U : ℝ → H → H) (V : ℝ → K → K) (A : Obs → H → H)
    (B : Obs → K → K) (Z W : Src → ℂ) : Prop :=
  ∃ T : H ≃ₗᵢ[ℂ] K, T Ω = ω ∧ (∀ t x, T (U t x) = V t (T x)) ∧
    (∀ i x, T (A i x) = B i (T x)) ∧ ∀ j, Z j = W j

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

-- Solved. Use the mixing matrices arising from the allowed nondegenerate Yukawa pairs.

def families (mixing : (n : ℕ) → Set (Mat (Fin n))) : Prop :=
  ∀ n : ℕ, 0 < n →
    let castList := (List.replicate n (Charges.family (2/3) (-1))).flatten
    (Charges.Consistent castList ∧ ∃ V ∈ mixing n, cpQuartet V) ↔ 3 ≤ n

-- Solved. A nonzero Majorana term acquires twice the field's phase.
def neutrinoCharges : Prop :=
  (∀ u e, Charges.Consistent (Charges.familyWithNeutrino u e) →
    (∀ t : ℝ, Complex.exp ((2 * Charges.neutrino e * t : ℝ) * Complex.I) = 1) →
    Charges.neutrino e = 0 ∧ u = 2/3 ∧ e = -1) ∧
  ∃ u e, Charges.Consistent (Charges.familyWithNeutrino u e) ∧ Charges.neutrino e ≠ 0

-- U22. φ is arg det(Mu Md). The potential and dipole must come from the same theory.
-- U22 strong-cp
def strongCP (V : Mat (Fin 3)) (φ limit : ℝ) (potential dipole : ℝ → ℝ → ℝ) : Prop :=
  cpQuartet V ∧ ∀ θ, (∃ a, IsMinOn (potential θ) univ a) ∧
    ∀ a, IsMinOn (potential θ) univ a →
      (∃ k : ℤ, θ + φ + a = 2 * Real.pi * k) ∧ |dipole θ a| ≤ limit

-- U29. Use the 3+1 dimensional spectrum with continuous-spin radius ρ and scalar
-- mass m. Supply the physical channels and residues, the Wigner action, and
-- the common analytic sheets of each candidate before testing the amplitudes.
-- The soft prescription gives the regulated amplitude as the cutoff ε falls.
-- For S = 1 + iT, cut j k is the phase-space contraction of Tⱼ† with Tₖ.
-- split j k contracts the two lower-point amplitudes over the pole states.
structure ScatteringData (Channel Motion Pole : Type) where
  mixed : Set Channel
  act : Motion → Channel → Channel
  phase : Motion → Channel → ℂ
  reverse : Channel → Channel
  crossed : Channel → Channel
  crossingPhase : Channel → ℂ
  sheet : Channel → Set ℂ
  physicalPoint : Channel → ℂ
  crossedPoint : Channel → ℂ
  poleChannel : Pole → Channel
  polePoint : Pole → ℂ
  connected : ℕ → Channel → ℂ
  regulated : ℝ → ℕ → Channel → ℂ
  full : ℕ → Channel → ℂ
  cut : ℕ → ℕ → Channel → ℂ
  split : ℕ → ℕ → Pole → ℂ

-- U29 continuous-spin-scattering
def continuousSpinScattering {Channel Motion Pole : Type} (ρ m : ℝ)
    (models : ℝ → ℝ → Set (ScatteringData Channel Motion Pole)) : Prop :=
  0 < ρ ∧ 0 < m ∧ ∃ T ∈ models ρ m,
    (∃ n, ∃ c ∈ T.mixed, T.connected n c ≠ 0) ∧
    ∀ n : ℕ, ∃ F : Channel → ℂ → ℂ,
      (∀ c, IsOpen (T.sheet c) ∧ IsConnected (T.sheet c) ∧
        AnalyticOnNhd ℂ (F c) (T.sheet c) ∧
        T.physicalPoint c ∈ closure (T.sheet c) ∧ T.crossedPoint c ∈ closure (T.sheet c) ∧
        Tendsto (F c) (𝓝[T.sheet c] (T.physicalPoint c)) (𝓝 (T.connected n c)) ∧
        Tendsto (F c) (𝓝[T.sheet c] (T.crossedPoint c))
          (𝓝 (T.crossingPhase c * T.connected n (T.crossed c))) ∧
        Tendsto (fun ε => T.regulated ε n c) (𝓝[>] 0) (𝓝 (T.connected n c)) ∧
        (∀ g, T.connected n (T.act g c) = T.phase g c * T.connected n c) ∧
        -Complex.I * (T.full n c - star (T.full n (T.reverse c))) =
          ∑ j ∈ Finset.range (n+1), T.cut j (n-j) c) ∧
      ∀ p, let c := T.poleChannel p
           let z₀ := T.polePoint p
           z₀ ∈ closure (T.sheet c) ∧ z₀ ∉ T.sheet c ∧
           Tendsto (fun z => (z-z₀) * F c z) (𝓝[T.sheet c] z₀)
             (𝓝 (∑ j ∈ Finset.range (n+1), T.split j (n-j) p))

-- U19. One pair (scalar mass, portal coupling) must fit all independently fixed data.
-- U19 scalar-dark-matter
def scalarMatter {n : ℕ} (allowed : Set (ℝ × ℝ)) (relic cross : ℝ × ℝ → ℝ)
    (power : ℝ × ℝ → Fin n → ℝ) (abundance : Set ℝ) (bands : Fin n → Set ℝ)
    (limit : ℝ → ℝ) : Prop :=
  ∃ p ∈ allowed, relic p ∈ abundance ∧ (∀ i, power p i ∈ bands i) ∧ cross p ≤ limit p.1

-- U20. η is the ratio predicted by evolving the coupled kinetic equations.
-- U20 heavy-neutrino-baryogenesis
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

/-! ## Quantum gravity -/

-- U23. p is the wave number magnitude. The constants must work at every regulator.
-- U23 planck-scale-graviton-dispersion
def dispersion {Reg : Type} (ω : Reg → ℝ → ℝ) (G h : ℝ) : Prop :=
  ∃ α C q₀ : ℝ, 0 ≤ C ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ r p, 0 < p →
    let q := G * h * p^2
    0 < q → q ≤ q₀ → |ω r p ^ 2 / p^2 - 1 - α * q| ≤ C * q^2

-- Finite packet benchmark retained for CheckShellEvaporation.lean.
-- The final isometry and entropy come from the sequential emission maps.
-- err n k is the supremum of trace distances over inputs and all k-packet subsets.
def evaporation (finalDim : ℕ → ℕ → ℕ) (maxEntropy : ℕ → ℕ → ℝ)
    (err : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ d, 2 ≤ d → (∀ᶠ n in atTop, finalDim d n = 1 ∧ maxEntropy d n = 0) ∧
    ∀ k, Tendsto (fun n => err d n k) atTop (𝓝 0)

-- U24. H is the full collapse sector. K includes soft modes in the original
-- asymptotic region. Derive Φ, the remnant probability and time translations
-- from the same dynamics in the regulator-free late-time limit.
-- Φ ψ χ x y = ⟨x|Φ(|ψ⟩⟨χ|)|y⟩. See CheckEvaporationEndpoint.lean for the
-- equivalent tests using external references and regulated matrix elements.
-- The low-energy limit, Hawking flux and mass loss remain required in todo.txt.
-- U24 black-hole-evaporation-unitarity
def evaporationScattering {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    (remnant : H → ℝ) (Φ : H → H → K → K → ℂ) : Prop :=
  (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧
  ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧
    ∀ ψ χ x y, Φ ψ χ x y = inner ℂ x (V ψ) * inner ℂ (V χ) y

-- U24. Fix the microscopic Hamiltonians, collapse sector and instruments
-- before testing recovery. The incident source and the local detector
-- must pass independent calibrations. Both answers require the same
-- collapse, Hawking emission, probability and energy tests.
def evaporationFromCollapse {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] (S : EvaporationCollapse.Setup H K J) : Prop :=
  EvaporationStatement.Positive S

-- A defect in the setup alone does not constitute a counterexample.
def evaporationCounterexample {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] (S : EvaporationCollapse.Setup H K J) : Prop :=
  EvaporationStatement.Negative S

-- Stronger, closed question about what the stated tests force across
-- models. The positive assertion includes existence of a qualified model.
def evaporationForced : Prop := EvaporationStatement.Forced

def evaporationCountermodel : Prop := EvaporationStatement.Countermodel

-- Existence must be established independently of either verdict.
def evaporationRealizable : Prop := EvaporationStatement.Realizable

-- U21. μ is supplied by the boundary rule. volume is evaluated on the evolved cell.
-- U21 cosmic-initial-conditions
def entropyArrow {Ω : Type} (μ : ℕ → Set Ω → ℝ) (volume : ℕ → ℝ → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
    Tendsto (fun n => μ n {x | c * n ≤ Real.log (volume n (t n) x) -
      Real.log (volume n 0 x)}) atTop (𝓝 1)

end UnsolvedTargets
end
