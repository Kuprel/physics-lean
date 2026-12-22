import math.UnsolvedTargets

/-!
# Open questions at fixed numerical values

The general models and thermal trace are in math.UnsolvedTargets.
The values below specify the questions to be tested in these models.
-/
open Theory Filter Set MeasureTheory
open scoped Topology ComplexOrder Distributions
noncomputable section
namespace UnsolvedTargets

namespace Ising

/-- The set contains 0, where every susceptibility is 1. Classically it is [0, β_c): it is
bounded (Peierls), susceptibilities grow with β (Griffiths) and are unbounded at β_c (Simon,
Lieb). Aizenman, Barsky and Fernández showed that magnetization starts at the same β_c. -/
def criticalBeta : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ BddAbove (range (susceptibility β))}

/-- The moments of μ are the limits of the box correlations at β_c. Once the box contains A,
the correlations increase with L (Griffiths), so the limits exist and are the moments of a law.
Moments of ±1 spins determine the law, so μ is unique. The transition is continuous (Aizenman,
Duminil-Copin, Sidoravicius 2015), so μ is the unique Gibbs law (Lebowitz, Martin-Löf). -/
def freeLimit (μ : Measure Spins) : Prop :=
  ∀ A : Finset (Fin 3 → ℤ),
    Tendsto (fun L => mean criticalBeta L fun σ => ∏ x ∈ A, spin σ x) atTop
      (𝓝 (∫ σ, ∏ x ∈ A, spin σ x ∂μ))

end Ising

-- U13 critical-3d-ising-limit
def criticalIsing : Prop :=
  ∃ μ : Measure Spins, IsProbabilityMeasure μ ∧ Ising.freeLimit μ ∧ ∀ f₀ : Test3,
  let Z := fun a => Real.sqrt (∫ σ, magnetization a f₀ σ ^ 2 ∂μ)
  let Φ := fun a f σ => magnetization a f σ / Z a
  let point := fun (a : ℝ) (x : Space3) (σ : Spins) =>
    spin σ (fun j => ⌊x j / a⌋) / Z a
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  (∀ x, 0 ≤ f₀ x) → (∃ x, 0 < f₀ x) →
  (∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < Z a) ∧
  ∃ F : ℝ → (Test3 →L[ℝ] ℝ), ∃ Δ : ℝ, ∃ C : (n : ℕ) → (Fin n → Space3) → ℝ,
    0 < Δ ∧ spinCovariance Δ C ∧
    (∀ f, Measurable (fun t => F t f) ∧
      Tendsto (fun a => ∫ σ, Complex.exp (Complex.I * (Φ a f σ : ℂ)) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ t, Complex.exp (Complex.I * (F t f : ℂ)) ∂ν))) ∧
    (∫ t, F t f₀ ^ 2 ∂ν) = 1 ∧
    (∃ f, ∫ t, Complex.exp (Complex.I * (F t f : ℂ)) ∂ν ≠
      (Real.exp (-(∫ t, F t f ^ 2 ∂ν) / 2) : ℂ)) ∧
    (∀ n (x : Fin n → Space3), Function.Injective x →
      Tendsto (fun a => ∫ σ, ∏ i, point a (x i) σ ∂μ) (𝓝[>] 0) (𝓝 (C n x))) ∧
    (∀ n (f : Fin n → Test3), Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) →
      Integrable (fun t => ∏ i, F t (f i)) ν ∧
      (∫ t, ∏ i, F t (f i) ∂ν) = ∫ x : Fin n → Space3, C n x * ∏ i, f i (x i)) ∧
    ∃ x : Fin 4 → Space3, Function.Injective x ∧
      let pair := fun i j => C 2 ![x i, x j]
      C 4 x ≠ pair 0 1 * pair 2 3 + pair 0 2 * pair 1 3 + pair 0 3 * pair 1 2

/-- The two left-handed spin components at rest give A I and
W₀ I + (q⁰/m_p) W₁ (I − σz) in proton units. In particular, the spin-up
matrix element isolates W₀, as CheckTargetSanity.spin_up_ratio shows.
Taking the lattice proton mass to zero sets the continuum limit at fixed
physical proton mass. -/
-- U19 proton-decay-form-factor
def protonDecayFormFactor (data : ProtonDecay.Bare → ℕ → ℕ → ProtonDecay.Correlators) : Prop :=
  ∃ bare : ℕ → ProtonDecay.Bare, ∃ s : ℕ → ProtonDecay.Measurement,
    (∀ n, ProtonDecay.extract (data (bare n)) (s n)) ∧
    Tendsto (fun n => (s n).proton) atTop (𝓝 0) ∧
    Tendsto (fun n => (s n).pion / (s n).proton) atTop (𝓝 (135 / 938)) ∧
    Tendsto (fun n => (s n).kaon / (s n).proton) atTop (𝓝 (495 / 938)) ∧
    ∃ A W₀ W₁ : ℂ, A ≠ 0 ∧
      let k : ℂ := (1 - (135 / 938 : ℂ)^2) / 2
      Tendsto (fun n => (s n).vacuum) atTop (𝓝 (A • (1 : Mat (Fin 2)))) ∧
      Tendsto (fun n => (s n).transition) atTop
        (𝓝 (W₀ • (1 : Mat (Fin 2)) + (k * W₁) • (1 - Qubit.σz))) ∧
      0 < ‖W₀‖ / ‖A‖

namespace BFSS

def coefficient : ℝ :=
  (9 / 14) * ((4 : ℝ)^13 * 15^2 * (Real.pi / 7)^14) ^ (1 / 5 : ℝ)

end BFSS

/-- The order is large N at fixed mass and temperature, then removal
of the BMN mass, then low temperature. -/
-- U16 bfss-thermal-energy
def bfssThermalEnergy (levels : ℕ → ℝ → ℕ → ℝ) : Prop :=
  observableLimit (𝓝[>] (0 : ℝ)) (fun T =>
    observableLimit (𝓝[>] (0 : ℝ)) (fun μ =>
      observableLimit atTop (fun (N : ℕ) (r : ℝ) =>
        0 < N ∧ ∃ E : ℝ, BFSS.thermalEnergy (levels N μ) T E ∧
          r = E / ((N : ℝ)^2 * T ^ (14 / 5 : ℝ))))) BFSS.coefficient

namespace AdSCharges

def corner : ℂ := ⟨1/2, Real.sqrt 3/2⟩

end AdSCharges

-- S τ consists of the dimensions of unprotected scalar singlet
-- superconformal primaries with nonzero coefficient in the stress
-- multiplet bottom-component OPE of the SU(2) theory at τ.
-- U30 self-dual-scalar-maximum
def selfDualScalarMaximum (S : ℂ → Set ℝ) : Prop :=
  ∃ d : ℂ → ℝ, IsLeast (S AdSCharges.corner) (d AdSCharges.corner) ∧
    ∀ τ, AdSCharges.chamber τ → IsLeast (S τ) (d τ) ∧
      (τ ≠ AdSCharges.corner → d τ < d AdSCharges.corner)

namespace AdSCharges

def density (i : Fin 5) : ℝ := if i.val < 3 then 3/4 else 5/4

def window (N : ℕ) (δ : ℝ) (q : QuantumNumbers) : Prop :=
  ∀ i, |(q i:ℝ)/(2*(N:ℝ)^2)-density i| ≤ δ

end AdSCharges

-- states N lists the joint charges of an orthonormal basis of the exact
-- 1/16-BPS space, with multiplicity. Both parities contribute positively.
open AdSCharges in
-- U31 ads-black-hole-degeneracy
def adsBlackHoleDegeneracy {Basis : ℕ → Type*} (states : ∀ N, Basis N → QuantumNumbers) : Prop :=
  ∃ count : ℕ → ℝ → ℕ,
    (∀ N, 2 ≤ N → ∀ δ : ℝ, 0 < δ →
      Nonempty ({v // window N δ (states N v)} ≃ Fin (count N δ))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0:ℝ) δ₀,
      ∀ᶠ N in atTop, 0 < count N δ ∧
        |Real.log (count N δ : ℝ)/(N:ℝ)^2 - Real.pi*Real.sqrt 7/2| < ε

end UnsolvedTargets
