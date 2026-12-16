import Mathlib
import FromAxioms.Qubit

/-!
# Continuity is enough for the Schrödinger equation

Step 4 of the page reads the change that time brings as a steady rotation and arrives at the
Schrödinger equation. The file `Qubit.lean` proves that step under the assumption that the
family of changes `U t` has a rate of change at time zero. This file replaces that assumption
by a weaker one: `U t` varies continuously with `t`. Continuity then gives the rate of change.

Continuity in time is a regularity assumption of its own. It is not rule pure-state reachability of the page. pure-state reachability
says that any pure state can be carried to any other along a continuous path of reversible
changes; it says nothing about how the change brought by a wait of `t` depends on `t`. A family
that composes like time can fail to be continuous: if `f` is an additive function of `ℝ` that is
not linear, the turns by the angle `f t` compose like time, but they jump about near `t = 0`
and have no rate of change. So this
file takes continuity as a hypothesis, and `continuous_of_continuousAt_zero` shows that
continuity at time zero is enough: a very short wait changes almost nothing.

## PreparationRules

* `A` is a complete normed algebra, for example the complex `n × n` matrices.
* `U t` is the change that time `t` brings. It composes like time: `U (s + t) = U s * U t`.
* `U` is continuous in `t`. This is assumed, not derived from finite state geometry to exact bit tests.

## Main results

* `one_parameter_group_differentiable`: a continuous family that composes like time has a
  rate of change at every time, and the rate is `G * U t` for one fixed `G`.
* `schrodinger_from_continuity`: a continuous family of unitary changes that composes like
  time obeys the Schrödinger equation `dU/dt = -(i H) U` with a Hermitian `H`.
* `schrodinger_for_matrices`: the same for a system with `N` levels, stated entry by entry
  with no norm in the statement.
* `continuous_of_continuousAt_zero`, `schrodinger_from_continuity_at_zero`: continuity at time
  zero alone is enough.
* `exponential_family_meets_assumptions`: the family `exp (-(i t H))` is continuous, unitary
  and composes like time, so the assumptions can be met.

## The idea of the proof

Average `U` over a short stretch of time: `M = ∫ s in 0..a, U s`. An average is smoother than
the thing averaged. Because `U` is continuous and `U 0 = 1`, the average `M / a` is close to
`1` when `a` is small, so `M` has an inverse. The group law gives
`U t * M = ∫ s in t..t+a, U s`. The right side has a derivative in `t` by the fundamental
theorem of calculus. Multiply by the inverse of `M` and `U` itself has a derivative.
-/

namespace FromAxioms.Continuity

open MeasureTheory

/-! ### A continuous family that composes like time has a rate of change -/

/-- **Continuity gives a rate of change.** Let `U t` be a family of elements of a complete
normed algebra, one for each time. Suppose it composes like time (`U (s + t) = U s * U t`),
does nothing at time zero (`U 0 = 1`), and is continuous. Then `U` has a derivative at every
time, and the derivative is `G * U t` for one fixed element `G`, the generator. -/
theorem one_parameter_group_differentiable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (U : ℝ → A) (hgroup : ∀ s t, U (s + t) = U s * U t) (h0 : U 0 = 1)
    (hcont : Continuous U) : ∃ G : A, ∀ t, HasDerivAt U (G * U t) t := by
  -- a short stretch of time on which `U` stays within `1/2` of `1`
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) (1 / 2) (by norm_num)
  obtain ⟨a, ha, haδ⟩ : ∃ a : ℝ, 0 < a ∧ a < δ := ⟨δ / 2, by positivity, by linarith⟩
  have hsmall : ∀ s ∈ Set.uIoc (0 : ℝ) a, ‖(1 : A) - U s‖ ≤ 1 / 2 := by
    intro s hs
    rw [Set.uIoc_of_le ha.le] at hs
    have h1 : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2]
    have h2 := hclose h1
    rw [h0, dist_comm, dist_eq_norm] at h2
    exact h2.le
  -- the average of `U` over that stretch, times its length
  obtain ⟨M, hM⟩ : ∃ M : A, M = ∫ s in (0 : ℝ)..a, U s := ⟨_, rfl⟩
  have hint : IntervalIntegrable U volume 0 a := hcont.intervalIntegrable 0 a
  have hdiff : ‖a • (1 : A) - M‖ ≤ 1 / 2 * a := by
    have h1 : ∫ s in (0 : ℝ)..a, ((1 : A) - U s) = a • (1 : A) - M := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const, sub_zero, hM]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hsmall
    rw [h1, sub_zero, abs_of_pos ha] at h2
    exact h2
  -- so `M / a` is within `1/2` of `1`, and `M` has an inverse
  have hlt : ‖(1 : A) - a⁻¹ • M‖ < 1 := by
    have h1 : (1 : A) - a⁻¹ • M = a⁻¹ • (a • (1 : A) - M) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
    calc a⁻¹ * ‖a • (1 : A) - M‖ ≤ a⁻¹ * (1 / 2 * a) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ha.le)
      _ = 1 / 2 := by rw [mul_comm (1 / 2 : ℝ) a, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ < 1 := by norm_num
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hlt
  rw [sub_sub_cancel] at hu
  obtain ⟨Minv, hMM⟩ : ∃ Minv : A, M * Minv = 1 :=
    ⟨a⁻¹ • (↑u⁻¹ : A), by rw [mul_smul_comm, ← smul_mul_assoc, ← hu, Units.mul_inv]⟩
  -- the group law slides the stretch of time along
  have hshift : ∀ t, U t * M = ∫ s in t..(t + a), U s := by
    intro t
    have h1 : ∫ s in (0 : ℝ)..a, U t * U s = U t * ∫ s in (0 : ℝ)..a, U s :=
      (ContinuousLinearMap.mul ℝ A (U t)).intervalIntegral_comp_comm hint
    have h2 : ∫ s in (0 : ℝ)..a, U t * U s = ∫ s in (0 : ℝ)..a, U (t + s) := by
      simp only [hgroup]
    rw [hM, ← h1, h2, intervalIntegral.integral_comp_add_left, add_zero]
  -- so `U` is a difference of two integrals with a moving end, times a constant
  have hU : ∀ t, U t = ((∫ s in (0 : ℝ)..(t + a), U s) - ∫ s in (0 : ℝ)..t, U s) * Minv := by
    intro t
    rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable 0 (t + a))
      (hcont.intervalIntegrable 0 t), ← hshift t, mul_assoc, hMM, mul_one]
  have hF : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, U s) (U t) t := fun t =>
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- the fundamental theorem of calculus gives the rate of change at time zero
  have hderiv0 : HasDerivAt U ((U (0 + a) - U 0) * Minv) 0 := by
    have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..(t + a), U s) (U (0 + a)) 0 :=
      HasDerivAt.comp_add_const 0 a (hF (0 + a))
    exact ((h1.fun_sub (hF 0)).mul_const Minv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hU)
  -- and the group law carries it to every other time
  refine ⟨(U (0 + a) - U 0) * Minv, fun t => ?_⟩
  have h1 : HasDerivAt U ((U (0 + a) - U 0) * Minv) (t - t) := by
    rw [sub_self]
    exact hderiv0
  have h2 : HasDerivAt (fun s => U (s - t)) ((U (0 + a) - U 0) * Minv) t :=
    HasDerivAt.comp_sub_const t t h1
  have h3 : HasDerivAt (fun s => U (s - t) * U t) ((U (0 + a) - U 0) * Minv * U t) t :=
    h2.mul_const (U t)
  have h4 : (fun s => U (s - t) * U t) = U := by
    funext s
    rw [← hgroup, sub_add_cancel]
  rw [h4] at h3
  exact h3

/-! ### Continuous reversible change obeys the Schrödinger equation -/

/-- **The Schrödinger equation from continuity.** Take any family `U t` of reversible changes,
one for each time, that composes like time (`U (s + t) = U s * U t`), keeps probabilities
(`star (U t) * U t = 1`), and is continuous in time. Then there is a Hermitian `H` with
`dU/dt = -(i H) U` at every time. That is the Schrödinger equation `i dU/dt = H U`, in units
where `ħ = 1`.

Compare `Qubit.schrodinger_forced`, which assumes a rate of change at time zero. Here only
continuity in time is assumed. That is a regularity hypothesis of its own: rule pure-state reachability of the page
gives a continuous path between any two pure states, which is a different statement.

The setting is any complete complex normed star algebra with continuous star, for example
the complex `n × n` matrices. -/
theorem schrodinger_from_continuity {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    (U : ℝ → A) (hgroup : ∀ s t, U (s + t) = U s * U t) (hunit : ∀ t, star (U t) * U t = 1)
    (hcont : Continuous U) :
    ∃ H : A, star H = H ∧ ∀ t, HasDerivAt U (-(Complex.I • H) * U t) t := by
  -- a unitary family that composes like time does nothing at time zero
  have hU0 : U 0 = 1 := by
    have h1 : U 0 = U 0 * U 0 := by
      have h := hgroup 0 0
      rwa [add_zero] at h
    calc U 0 = (star (U 0) * U 0) * U 0 := by rw [hunit 0, one_mul]
      _ = star (U 0) * (U 0 * U 0) := by rw [mul_assoc]
      _ = star (U 0) * U 0 := by rw [← h1]
      _ = 1 := hunit 0
  obtain ⟨G, hG⟩ := one_parameter_group_differentiable U hgroup hU0 hcont
  have hderiv : HasDerivAt U G 0 := by
    have h := hG 0
    rwa [hU0, mul_one] at h
  exact Qubit.schrodinger_forced U G hgroup hunit hderiv

/-- **Continuity at time zero is enough.** A family that composes like time is continuous at
every time as soon as it is continuous at time zero, because `U (t + h) = U t * U h`. -/
theorem continuous_of_continuousAt_zero {A : Type*} [NormedRing A] (U : ℝ → A)
    (hgroup : ∀ s t, U (s + t) = U s * U t) (hc : ContinuousAt U 0) :
    Continuous U := by
  rw [continuous_iff_continuousAt]
  intro t
  have hshift : (fun s => U t * U (s - t)) = U := by
    funext s
    rw [← hgroup, add_sub_cancel]
  have hsub : ContinuousAt (fun s : ℝ => s - t) t := (continuous_sub_right t).continuousAt
  have hc' : ContinuousAt (fun s => U (s - t)) t :=
    ContinuousAt.comp_of_eq hc hsub (sub_self t)
  rw [← hshift]
  exact continuousAt_const.mul hc'

/-- **The Schrödinger equation from continuity at time zero.** As
`schrodinger_from_continuity`, with continuity assumed only at time zero. -/
theorem schrodinger_from_continuity_at_zero {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    (U : ℝ → A) (hgroup : ∀ s t, U (s + t) = U s * U t) (hunit : ∀ t, star (U t) * U t = 1)
    (hc : ContinuousAt U 0) :
    ∃ H : A, star H = H ∧ ∀ t, HasDerivAt U (-(Complex.I • H) * U t) t :=
  schrodinger_from_continuity U hgroup hunit (continuous_of_continuousAt_zero U hgroup hc)

/-- **The assumptions can be met.** For a Hermitian `H` the family `U t = exp (-(i t H))`
composes like time, keeps probabilities, and is continuous. So `schrodinger_from_continuity`
is not an empty statement. -/
theorem exponential_family_meets_assumptions {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] (H : A)
    (hH : star H = H) :
    (∀ s t : ℝ, NormedSpace.exp ((s + t) • (-(Complex.I • H)))
        = NormedSpace.exp (s • (-(Complex.I • H))) * NormedSpace.exp (t • (-(Complex.I • H)))) ∧
    (∀ t : ℝ, star (NormedSpace.exp (t • (-(Complex.I • H))))
        * NormedSpace.exp (t • (-(Complex.I • H))) = 1) ∧
    Continuous fun t : ℝ => NormedSpace.exp (t • (-(Complex.I • H))) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨h1, h2, -⟩ := Qubit.schrodinger_solution H hH
  exact ⟨h1, h2, NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)⟩

/-! ### The same for a system with `N` levels -/

section Matrices

open scoped Matrix Matrix.Norms.L2Operator

/-- **The Schrödinger equation for `N` levels, from continuity.** Let `U t` be an `N × N`
complex matrix for each time `t`. Suppose the family composes like time, every `U t` is
unitary, and every entry of `U t` is a continuous function of `t` (an assumption of its own,
not rule pure-state reachability). Then there is a Hermitian
matrix `H`, the Hamiltonian, such that every entry of `U` has a derivative at every time and
`dU/dt = -(i H) U`.

No norm on matrices appears in the statement. The proof uses the operator norm and then
`schrodinger_from_continuity`. -/
theorem schrodinger_for_matrices {N : ℕ} (U : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hgroup : ∀ s t, U (s + t) = U s * U t) (hunit : ∀ t, (U t)ᴴ * U t = 1)
    (hcont : ∀ i j, Continuous fun t => U t i j) :
    ∃ H : Matrix (Fin N) (Fin N) ℂ, H.IsHermitian ∧
      ∀ t i j, HasDerivAt (fun s => U s i j) ((-(Complex.I • H) * U t) i j) t := by
  have hc : Continuous U := continuous_matrix hcont
  obtain ⟨H, hH, hd⟩ := schrodinger_from_continuity U hgroup hunit hc
  refine ⟨H, hH, fun t i j => ?_⟩
  -- reading off one entry is a continuous linear map, so it passes through the derivative
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact (L.hasFDerivAt (x := U t)).comp_hasDerivAt t (hd t)

end Matrices

end FromAxioms.Continuity
