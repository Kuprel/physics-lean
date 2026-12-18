import math.BoltzmannCurrent
import math.PremiseLinks
import math.SpectralBounds

/-!
# Entropy along one affinely parametrized generator

Use a parallel orthonormal frame with k=(1,1,0,0). The labels are held
fixed in this frame. the energy bound is applied to states with any finite number of
copies of a free particle. Combining the energy floor with the mass
shell makes the flux weight -p·k nonnegative. A separate bound on how
rapidly each occupation changes will control the flux derivative.
-/
namespace Theory.GasFlux
noncomputable section
open MeasureTheory Real BoltzmannCollision BoltzmannCurrent PremiseLinks
  LightSheets Horizon Matrix

variable {P : Type*} [MeasurableSpace P]

def levels (p : P → Four) : Set ℝ :=
  {e | ∃ (q : P) (n : ℕ), e = n * p q 0}

def shell (p : P → Four) (m : ℝ) : Prop :=
  ∀ q, Wigner.interval (p q) = -m^2

def weight (p : P → Four) (q : P) := p q 0 - p q 1

variable {p : P → Four} {m L : ℝ}

def lower (v : Four) (i : Fin 4) := if i = 0 then -v i else v i

def stress (μ : Measure P) (p : P → Four) (f : P → ℝ) : Form :=
  Matrix.of fun i j => ∫ q, lower (p q) i * lower (p q) j * f q ∂μ

def finiteStress (μ : Measure P) (p : P → Four) (f : P → ℝ) : Prop :=
  ∀ i j, Integrable (fun q => lower (p q) i * lower (p q) j * f q) μ

variable {μ : Measure P} {f : P → ℝ}

theorem null_energy (h : finiteStress μ p f) :
    Integrable (fun q => weight p q ^ 2 * f q) μ ∧
    quad (stress μ p f) ray = ∫ q, weight p q ^ 2 * f q ∂μ := by
  let C := fun i j q => lower (p q) i * lower (p q) j * f q
  have he : (fun q => weight p q ^ 2 * f q) =
      fun q => (C 0 0 q + C 0 1 q) + (C 1 0 q + C 1 1 q) := by
    funext q
    simp [weight, C, lower]
    ring
  have hi (i j : Fin 4) : Integrable (C i j) μ := h i j
  rw [he]
  refine ⟨((hi 0 0).add (hi 0 1)).add ((hi 1 0).add (hi 1 1)), ?_⟩
  rw [ray, quad_vec, integral_add (f := fun q => C 0 0 q + C 0 1 q)
      (g := fun q => C 1 0 q + C 1 1 q) ((hi 0 0).add (hi 0 1)) ((hi 1 0).add (hi 1 1)),
    integral_add (hi 0 0) (hi 0 1), integral_add (hi 1 0) (hi 1 1)]
  simp [stress, C]

def flux (μ : Measure P) (p : P → Four) (F : ℝ → P → ℝ) (t : ℝ) :=
  moment μ (weight p) (F t)

theorem current_flux {F : Four → P → ℝ} {x : Four}
    (hi : ∀ i, Integrable (fun q => p q i * entropy (F x q)) μ) :
    current μ p F x 0 - current μ p F x 1 = moment μ (weight p) (F x) := by
  unfold current moment weight
  rw [← integral_sub (hi 0) (hi 1)]
  simp only [sub_mul]

variable {F : ℝ → P → ℝ} {t ℏ : ℝ}

/-- One sufficient scale separation. The allowed relative change of
each occupation is smaller for a large absolute logarithm. -/
def slow (μ : Measure P) (p : P → Four) (F : ℝ → P → ℝ) (ℏ t : ℝ) : Prop :=
  ∀ᵐ q ∂μ, (1 + |log (F t q)|) * |deriv (fun r => F r q) t| ≤
    2 * π / ℏ * weight p q * F t q

def rate (μ : Measure P) (p : P → Four) (F : ℝ → P → ℝ) (t : ℝ) :=
  ∫ q, integrand (weight p) F t q ∂μ
end
end Theory.GasFlux

namespace Theory.GasFlux
noncomputable section
open MeasureTheory Real BoltzmannCollision BoltzmannCurrent PremiseLinks
  LightSheets Horizon Matrix

variable {P : Type*} [MeasurableSpace P]

variable {p : P → Four} {m L : ℝ}

omit [MeasurableSpace P] in
theorem future (floor : EnergyFloor (levels p) L) (q : P) : 0 ≤ p q 0 := by
  by_contra! hn
  obtain ⟨n, hn'⟩ := exists_nat_gt ((-L) / (-p q 0))
  have lt := (div_lt_iff₀ (neg_pos.mpr hn)).mp hn'
  have ht := floor _ ⟨q,n,rfl⟩
  linarith

omit [MeasurableSpace P] in
theorem incoming (floor : EnergyFloor (levels p) L) (hs : shell p m) (q : P) :
    0 ≤ weight p q := by
  have he := hs q
  unfold Wigner.interval at he
  unfold weight
  nlinarith [future floor q, sq_nonneg m, sq_nonneg (p q 2), sq_nonneg (p q 3)]

variable {μ : Measure P} {f : P → ℝ}

variable {F : ℝ → P → ℝ} {t ℏ : ℝ}

theorem gradient (floor : EnergyFloor (levels p) L) (hs : shell p m)
    (hr : Regular μ (weight p) F t) (ht : finiteStress μ p (F t)) (h : slow μ p F ℏ t) :
    HasDerivAt (flux μ p F) (rate μ p F t) t ∧
    |rate μ p F t| ≤ 2 * π / ℏ * quad (stress μ p (F t)) ray := by
  obtain ⟨hi, hd⟩ := hr.differentiate
  obtain ⟨he, hq⟩ := null_energy ht
  refine ⟨hd, ?_⟩
  rw [hq, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae hi.abs (he.const_mul _) ?_)
  filter_upwards [h] with q hq'
  have hw := incoming floor hs q
  simp only [integrand, abs_mul, abs_neg, abs_of_nonneg hw]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans hq') hw)
  exact le_of_eq (by ring)

/-- A sufficient initial data condition in terms of the occupation
numbers and the incident particle count. -/
theorem initial {B θ : ℝ} (floor : EnergyFloor (levels p) L) (hs : shell p m)
    (hr : Regular μ (weight p) F 0)
    (hn : Integrable (fun q => weight p q * F 0 q) μ)
    (hc : ∀ᵐ q ∂μ, 0 < F 0 q ∧ -log (F 0 q) ≤ B)
    (hb : (1+B) * (∫ q, weight p q * F 0 q ∂μ) ≤ θ) : flux μ p F 0 ≤ θ := by
  apply le_trans _ hb
  rw [← integral_const_mul]
  apply integral_mono_ae hr.finite (hn.const_mul _)
  filter_upwards [hc] with q hq
  have hp := mul_nonneg (incoming floor hs q) hq.1.le
  unfold entropy
  linarith [mul_le_mul_of_nonneg_left hq.2 hp]
end
end Theory.GasFlux
