import FromAxioms.SpinTwoEquation

/-!
# Stationarity and reciprocity over a full period

Integrate the first-order action and the matter term of a single real
wave over one period in phase, per unit transverse volume. Any direction
with k · y = 1 parametrizes the phase. This includes null wave vectors.
The integral fixes the same relative normalization as the two real
quadratures, since the squared sine and cosine each integrate to π.
-/
namespace FromAxioms.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse

theorem phase_direction {k : Vec} (hk : k ≠ 0) : ∃ y : Vec, k ⬝ᵥ y = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  exact ⟨Pi.single i (k i)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hi]⟩

/-- The inverse metric and the stress have the same cosine profile. -/
def matterWave (k : Vec) (h T : Field) : Scalar :=
  (-(1/2) : ℝ) • pair (mode (cosine k 0) (inverseChange h)) (mode (cosine k 0) (of T))

def period (κ : ℝ) (k y : Vec) (T h : Field) (C : Connection) :=
  ∫ θ in (0 : ℝ)..2*Real.pi, ev (θ • y) (wave κ k h C 0 + matterWave k h T)

variable {k y : Vec} {h T : Field} {κ : ℝ} {C : Connection}

theorem matter_at (k : Vec) (h T : Field) (x : Vec) :
    ev x (matterWave k h T) = Real.cos (phase k 0 x)^2 * matter h T := by
  rw [matterWave, map_smul, smul_eq_mul, pair_at, mode_at, mode_at, pair_smul,
    pair_comm (inverseChange h), pair_smul, pair_comm (of T), matter]
  change -(1/2 : ℝ) * (Real.cos (phase k 0 x) * (Real.cos (phase k 0 x) * _)) = _
  ring

theorem period_eq (hy : k ⬝ᵥ y = 1) (κ : ℝ) (T h : Field) (C : Connection) :
    period κ k y T h C = Real.pi * coupled κ k T h C 0 := by
  have e (θ : ℝ) : ev (θ • y) (wave κ k h C 0 + matterWave k h T) =
      Real.cos θ ^ 2 * (SpinTwoSource.scale κ * mixed k h C + matter h T) +
      Real.sin θ ^ 2 * (SpinTwoSource.scale κ * bilinear C C) := by
    rw [map_add, evaluate, matter_at, phase, dotProduct_smul, hy, smul_eq_mul, mul_one,
      add_zero]
    ring
  simp only [period, e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_cos_sq, integral_sin_sq, Real.sin_two_pi, Real.sin_zero, coupled,
    physical_eq, action]
  ring


/-- Only the connection varies in this test of the integral. -/
def PeriodStationary (κ : ℝ) (k y : Vec) (T h : Field) (C : Connection) : Prop :=
  TorsionFree C ∧ ∀ P : Connection, TorsionFree P →
    HasDerivAt (fun t : ℝ => period κ k y T h (C + t • P)) 0 0

theorem period_stationary_iff (hy : k ⬝ᵥ y = 1) (hκ : κ ≠ 0) :
    PeriodStationary κ k y T h C ↔ Stationary k h C := by
  rw [← stationary_iff hκ k h C 0]
  simp only [PeriodStationary, period_eq hy, coupled]
  apply and_congr_right
  intro _
  refine forall_congr' fun P => imp_congr_right fun _ => ?_
  constructor
  · intro hp
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul,
      add_sub_cancel_right] using! (hp.const_mul Real.pi⁻¹).sub_const (matter h T)
  · intro hp
    simpa using! (hp.add_const (matter h T)).const_mul Real.pi

theorem period_first (hy : k ⬝ᵥ y = 1) (hκ : κ ≠ 0) (hh : Sym h)
    (hc : PeriodStationary κ k y T h C) {u : Field} (hu : Sym u) :
    HasDerivAt (fun t : ℝ => period κ k y T (h + t • u) C)
      (Real.pi * (-(4*κ)⁻¹ * Reciprocity.pair u (residual κ k T h))) 0 := by
  simp only [period_eq hy]
  exact (first hκ hh ((period_stationary_iff hy hκ).mp hc) T 0 hu).const_mul Real.pi

/-- Interchanging two symmetric perturbations leaves the free action's
first variation unchanged at any pair of stationary connections. -/
theorem period_reciprocity (hy : k ⬝ᵥ y = 1) (hκ : κ ≠ 0)
    {u : Field} {P : Connection} (hh : Sym h) (hu : Sym u)
    (hc : PeriodStationary κ k y 0 h C) (hp : PeriodStationary κ k y 0 u P) :
    deriv (fun t : ℝ => period κ k y 0 (h + t • u) C) 0 =
      deriv (fun t : ℝ => period κ k y 0 (u + t • h) P) 0 := by
  rw [(period_first hy hκ hh hc hu).deriv, (period_first hy hκ hu hp hh).deriv]
  simp only [residual, smul_zero, sub_zero, reciprocal k h u hh hu]

/-- Varying both fields independently gives the weak Einstein equation
with its source fixed by the matter term in the same integral. -/
theorem period_equation (hy : k ⬝ᵥ y = 1) (hκ : κ ≠ 0) (hh : Sym h) (hT : Sym T) :
    (∃ C, PeriodStationary κ k y T h C ∧ ∀ u : Field, Sym u →
      HasDerivAt (fun t : ℝ => period κ k y T (h + t • u) C) 0 0) ↔
      candidate 1 (-1) 1 (-1) 1 k h = (2*κ) • T := by
  rw [← eliminate hκ hh hT 0]
  simp only [period_stationary_iff hy hκ, period_eq hy, Extremum, stationary_iff hκ]
  refine exists_congr fun C => and_congr_right fun _ => ?_
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  constructor
  · intro hp
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
      using! hp.const_mul Real.pi⁻¹
  · intro hp
    simpa using! hp.const_mul Real.pi

end
end FromAxioms.SpinTwoMode
