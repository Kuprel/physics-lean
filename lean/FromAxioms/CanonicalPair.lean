import Mathlib
import FromAxioms.Uncertainty

/-!
# Position and momentum on wave functions

The section "A smallest meaningful length" of the page uses the uncertainty relation between
position and momentum. `Uncertainty.canonical_pair` proves it for any two symmetric
measurements `A` and `B` with `A B - B A = i ħ`, and the page takes as given that position
and momentum are such a pair. This file builds the pair and checks it.

## The published result

Schrödinger showed in 1926 that his wave mechanics carries the matrices of Heisenberg, Born
and Jordan (Annalen der Physik 79, 734-756). A state of a particle on a line is a complex
wave function `ψ`. Position multiplies `ψ` by `x`. Momentum is `-i ħ` times the derivative of
`ψ`. Then `x (p ψ) - p (x ψ) = i ħ ψ`, the rule that Born and Jordan found for the matrices
in 1925 (Zeitschrift für Physik 34, 858-888). Kennard proved in 1927 that the spreads of
position and momentum then obey `Δx Δp ≥ ħ / 2` (Zeitschrift für Physik 44, 326-352). The
careful modern form lets both measurements act on the Schwartz functions, as in the chapter
on the uncertainty principle of B. C. Hall, Quantum Theory for Mathematicians (Springer,
2013).

## PreparationRules

* `Wave` is the space of wave functions on the line. They are Schwartz functions: smooth
  complex functions that fall off faster than any power of `1 / |x|`, and so do all their
  derivatives. Multiplying by `x` and taking the derivative both give a Schwartz function
  again. So position and momentum act on every wave function, and the result is again a
  wave function. This is the common invariant domain that the uncertainty relation needs.
* The inner product is the `L²` one, `⟪f, g⟫ = ∫ conj (f x) * g x dx` (`Wave.inner_def`). The
  squared length of `ψ` is `∫ |ψ x|² dx`, the total probability (`Wave.norm_sq_eq`).
* `position` multiplies by `x`, and `momentum ħ` is `-i ħ` times the derivative. Here `ħ` is
  any real number. No result needs its value or its sign.

## Main results

* `position_symmetric` and `momentum_symmetric`: both measurements are symmetric. For
  momentum this is integration by parts (`integral_conj_mul_deriv`). A Schwartz function
  vanishes at both ends of the line, so no boundary term is left.
* `commutator`: `x (p ψ) - p (x ψ) = i ħ ψ` for every wave function.
* `heisenberg`: `|ħ| / 2 ≤ spread x ψ * spread p ψ` for every wave function with
  `∫ |ψ x|² dx = 1`. The proof applies `Uncertainty.canonical_pair`.
* `spread_position_sq` and `spread_momentum_sq`: the two spreads written as integrals. The
  first is the usual standard deviation of the position, with weights `|ψ x|²`.
* `exists_unit`: there are wave functions with `∫ |ψ x|² dx = 1`, so `heisenberg` is not
  about an empty set.
* `not_finiteDimensional`: the wave functions do not form a space of finite dimension. A
  finite basis would turn position and momentum into square matrices with `X P - P X = i`,
  which `Uncertainty.no_canonical_pair_of_matrices` rules out.

## What is not here

* Wave functions on a line, with `x` and `-i ħ d/dx` as position and momentum, are the
  standard choice. They are taken as the model here and are not derived from the axioms. The
  Stone-von Neumann theorem says that every well-behaved canonical pair is this one written
  in other coordinates. That theorem is not proved here.
* Both measurements are symmetric on wave functions. Their extensions to self-adjoint maps
  on a larger part of `L²` are not built. The uncertainty relation does not need them.
* The momentum spread in `heisenberg` is the spread of the measurement `p` in the state `ψ`,
  that is the length of `p ψ - ⟨p⟩ ψ`. Kennard stated his bound for the spread of the
  momentum distribution `|ψ̂(k)|²` built from the Fourier transform. That the two agree is
  Plancherel's theorem for Schwartz functions, which is not proved here.
* `not_finiteDimensional` shows only that this model is not finite dimensional. The general
  fact that no pair of square matrices satisfies `X P - P X = i ħ` is
  `Uncertainty.no_canonical_pair_of_matrices`.
* The pair is built on a line only, not one pair for each of three directions in space.
-/

namespace FromAxioms.CanonicalPair

open MeasureTheory SchwartzMap ComplexConjugate

open scoped ContDiff

/-- A wave function on the line. It is a Schwartz function: a smooth complex function on the
line that falls off faster than any power of `1 / |x|`, as do all its derivatives. This type
is a copy of Mathlib's Schwartz space. The copy carries the `L²` inner product in place of the
Schwartz topology. -/
def Wave : Type := 𝓢(ℝ, ℂ)

namespace Wave

/-- Wave functions add point by point. -/
noncomputable instance : AddCommGroup Wave := inferInstanceAs (AddCommGroup 𝓢(ℝ, ℂ))

/-- A wave function can be multiplied by a complex number. -/
noncomputable instance : Module ℂ Wave := inferInstanceAs (Module ℂ 𝓢(ℝ, ℂ))

/-- A wave function is a function from the line to the complex numbers. -/
instance : FunLike Wave ℝ ℂ := inferInstanceAs (FunLike 𝓢(ℝ, ℂ) ℝ ℂ)

/-- A wave function seen as a square-integrable function on the line. -/
noncomputable def toL2 : Wave →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap

/-- The `L²` inner product on wave functions, taken from the square-integrable functions. Two
continuous functions that agree outside a set of length zero agree everywhere. So a wave
function whose square integrates to zero is zero. -/
noncomputable instance core : InnerProductSpace.Core ℂ Wave where
  inner f g := inner ℂ (toL2 f) (toL2 g)
  conj_inner_symm f g := inner_conj_symm _ _
  re_inner_nonneg f := inner_self_nonneg
  add_left f g h := by simp only [map_add, inner_add_left]
  smul_left f g r := by simp only [map_smul, inner_smul_left]
  definite f hf := by
    have h0 : toL2 f = toL2 0 := by rw [map_zero]; exact inner_self_eq_zero.mp hf
    exact injective_toLp (E := ℝ) (F := ℂ) 2 volume h0

/-- The length of a wave function, from the `L²` inner product. -/
noncomputable instance : NormedAddCommGroup Wave :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Wave functions form a space with an inner product. -/
noncomputable instance : InnerProductSpace ℂ Wave := InnerProductSpace.ofCore _

/-- **The inner product is an integral.** `⟪f, g⟫ = ∫ conj (f x) * g x dx`. -/
theorem inner_def (f g : Wave) : inner ℂ f g = ∫ x, conj (f x) * g x := by
  have h := inner_toL2_toL2_eq (H := ℝ) (V := ℂ) f g
  simp only [RCLike.inner_apply'] at h
  exact h

/-- **The squared length is the total probability.** `‖ψ‖² = ∫ |ψ x|² dx`. -/
theorem norm_sq_eq (ψ : Wave) : ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  rw [Uncertainty.norm_sq_eq, inner_def]
  have h : ∀ x, conj (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.conj_mul']
    push_cast
    ring
  simp_rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- A wave function has length one exactly when `∫ |ψ x|² dx = 1`. -/
theorem norm_eq_one_iff (ψ : Wave) : ‖ψ‖ = 1 ↔ ∫ x, ‖ψ x‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, pow_eq_one_iff_of_nonneg (norm_nonneg ψ) two_ne_zero]

end Wave

open Wave

/-- **Position.** It multiplies a wave function by `x`. Mathlib's `smulLeftCLM` keeps a
Schwartz function a Schwartz function, because `x` grows no faster than a power. -/
noncomputable def position : Wave →ₗ[ℂ] Wave :=
  (smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))).toLinearMap

/-- **Momentum.** It takes the derivative of a wave function and multiplies by `-i ħ`. -/
noncomputable def momentum (hbar : ℝ) : Wave →ₗ[ℂ] Wave :=
  (-(Complex.I * hbar)) • (derivCLM ℂ ℂ).toLinearMap

/-- Position multiplies the value at `x` by `x`. -/
theorem position_apply (ψ : Wave) (x : ℝ) : position ψ x = x * ψ x := by
  have hg : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  exact smulLeftCLM_apply_apply (F := ℂ) hg ψ x

/-- Momentum is `-i ħ` times the derivative. -/
theorem momentum_apply (hbar : ℝ) (ψ : Wave) (x : ℝ) :
    momentum hbar ψ x = -(Complex.I * hbar) * deriv ψ x :=
  rfl

/-- **Position is symmetric.** `⟪x f, g⟫ = ⟪f, x g⟫`, because `x` is real. -/
theorem position_symmetric : position.IsSymmetric := by
  intro f g
  rw [inner_def, inner_def]
  congr 1
  funext x
  rw [position_apply, position_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **Integration by parts on the line.** For two wave functions,
`∫ conj (f x) * g' x dx = -∫ conj (f' x) * g x dx`. Both functions vanish at both ends of the
line, so there is no boundary term. -/
theorem integral_conj_mul_deriv (f g : Wave) :
    ∫ x, conj (f x) * deriv g x = -∫ x, conj (deriv f x) * g x := by
  have h := integral_bilinear_deriv_right_eq_neg_left (E := ℂ) (F := ℂ) (V := ℂ) f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h
  exact h

/-- **Momentum is symmetric.** `⟪p f, g⟫ = ⟪f, p g⟫`. Integration by parts moves the
derivative from `f` to `g` and flips its sign, and the complex conjugate of `-i` flips the
sign back. -/
theorem momentum_symmetric (hbar : ℝ) : (momentum hbar).IsSymmetric := by
  intro f g
  rw [inner_def, inner_def]
  have e1 : ∀ x, conj (momentum hbar f x) * g x
      = (Complex.I * hbar) * (conj (deriv f x) * g x) := by
    intro x
    rw [momentum_apply, map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have e2 : ∀ x, conj (f x) * momentum hbar g x
      = -(Complex.I * hbar) * (conj (f x) * deriv g x) := by
    intro x
    rw [momentum_apply]
    ring
  simp_rw [e1, e2, integral_const_mul, integral_conj_mul_deriv]
  ring

/-- The product rule for `x ψ`: its derivative at `x` is `ψ x + x ψ' x`. -/
theorem deriv_position (ψ : Wave) (x : ℝ) :
    deriv (position ψ) x = ψ x + x * deriv ψ x := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y) (1 * ψ x + x * deriv ψ x) x :=
    h1.mul ((ψ : 𝓢(ℝ, ℂ)).hasDerivAt x)
  have h3 : (position ψ : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * ψ y := funext (position_apply ψ)
  rw [h3, h2.deriv, one_mul]

/-- **The canonical commutator.** `x (p ψ) - p (x ψ) = i ħ ψ` for every wave function. The
product rule gives `p (x ψ) = -i ħ ψ + x (p ψ)`, and the two `x (p ψ)` terms cancel. -/
theorem commutator (hbar : ℝ) (ψ : Wave) :
    position (momentum hbar ψ) - momentum hbar (position ψ) = (Complex.I * (hbar : ℂ)) • ψ := by
  apply DFunLike.ext _ _
  intro x
  change position (momentum hbar ψ) x - momentum hbar (position ψ) x
    = (Complex.I * (hbar : ℂ)) * ψ x
  rw [position_apply, momentum_apply, momentum_apply, deriv_position]
  ring

/-- **Heisenberg's uncertainty relation.** For every wave function `ψ` with
`∫ |ψ x|² dx = 1`, the spread of position times the spread of momentum is at least `|ħ| / 2`.
No sign of `ħ` is assumed. For `ħ > 0` this is `Δx Δp ≥ ħ / 2`.

Here the momentum spread is the length of `p ψ - ⟨p⟩ ψ`, the spread of the measurement `p` in
the state `ψ` (`spread_momentum_sq` writes it as an integral of `|ψ'|²`). Kennard's 1927 bound
is stated for the spread of the momentum distribution `|ψ̂(k)|²` built from the Fourier
transform. The two spreads agree by Plancherel's theorem, which this file does not prove. -/
theorem heisenberg (hbar : ℝ) (ψ : Wave) (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    |hbar| / 2 ≤ Uncertainty.spread position ψ * Uncertainty.spread (momentum hbar) ψ :=
  Uncertainty.canonical_pair position (momentum hbar) position_symmetric
    (momentum_symmetric hbar) hbar (commutator hbar) ψ ((norm_eq_one_iff ψ).mpr hψ)

/-- **The average position.** `mean x ψ = ∫ x |ψ x|² dx`. -/
theorem mean_position (ψ : Wave) :
    Uncertainty.mean position ψ = ∫ x, x * ‖ψ x‖ ^ 2 := by
  unfold Uncertainty.mean
  rw [inner_def]
  have h : ∀ x : ℝ, conj (ψ x) * position ψ x = ((x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [position_apply]
    push_cast
    rw [← Complex.conj_mul']
    ring
  simp_rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- **The spread of position is the standard deviation.** Its square is the integral of
`(x - m)² |ψ x|²`, where `m` is the average position. -/
theorem spread_position_sq (ψ : Wave) :
    Uncertainty.spread position ψ ^ 2
      = ∫ x, (x - Uncertainty.mean position ψ) ^ 2 * ‖ψ x‖ ^ 2 := by
  unfold Uncertainty.spread
  rw [norm_sq_eq]
  congr 1
  funext x
  have h : (position ψ - ((Uncertainty.mean position ψ : ℝ) : ℂ) • ψ) x
      = ((x - Uncertainty.mean position ψ : ℝ) : ℂ) * ψ x := by
    change position ψ x - ((Uncertainty.mean position ψ : ℝ) : ℂ) * ψ x = _
    rw [position_apply]
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **The spread of momentum from the slope.** For a wave function with `∫ |ψ x|² dx = 1`,
the square of the spread of momentum is `ħ² ∫ |ψ' x|² dx` minus the square of the average
momentum. -/
theorem spread_momentum_sq (hbar : ℝ) (ψ : Wave) (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    Uncertainty.spread (momentum hbar) ψ ^ 2
      = hbar ^ 2 * (∫ x, ‖deriv ψ x‖ ^ 2) - Uncertainty.mean (momentum hbar) ψ ^ 2 := by
  rw [Uncertainty.spread_sq _ (momentum_symmetric hbar) ψ ((norm_eq_one_iff ψ).mpr hψ),
    ← momentum_symmetric hbar ψ (momentum hbar ψ), ← Uncertainty.norm_sq_eq, norm_sq_eq,
    ← integral_const_mul]
  congr 1
  congr 1
  funext x
  rw [momentum_apply, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Some wave function is not zero.** A smooth bump that equals one near `0` and vanishes
outside `[-2, 2]` is a Schwartz function. -/
theorem exists_ne_zero : ∃ ψ : Wave, ψ ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : HasCompactSupport (fun x : ℝ => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (fun x : ℝ => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hs.toSchwartzMap hd, fun h => ?_⟩
  have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h0 : (b 0 : ℂ) = 0 := congrArg (fun φ : Wave => φ 0) h
  rw [h1, Complex.ofReal_one] at h0
  exact one_ne_zero h0

/-- **A wave function of length one exists.** Divide a nonzero wave function by its length.
So `heisenberg` is a statement about actual states. -/
theorem exists_unit : ∃ ψ : Wave, ∫ x, ‖ψ x‖ ^ 2 = 1 := by
  obtain ⟨ψ, hψ⟩ := exists_ne_zero
  exact ⟨_, (norm_eq_one_iff _).mp (norm_smul_inv_norm (𝕜 := ℂ) hψ)⟩

/-- **Infinitely many levels.** The wave functions do not form a space of finite dimension.
With a finite basis, position and momentum for `ħ = 1` would be square matrices `X` and `P`
with `X P - P X = i`, and `Uncertainty.no_canonical_pair_of_matrices` says that no matrices
do that. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ Wave := by
  intro hfin
  obtain ⟨ψ, hψ⟩ := exists_ne_zero
  have : Nontrivial Wave := ⟨⟨ψ, 0, hψ⟩⟩
  let b := Module.finBasis ℂ Wave
  have hN : 0 < Module.finrank ℂ Wave := Module.finrank_pos
  have hcomm : position * momentum 1 - momentum 1 * position
      = (Complex.I * ((1 : ℝ) : ℂ)) • (1 : Wave →ₗ[ℂ] Wave) := by
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    exact commutator 1 φ
  have h := Uncertainty.no_canonical_pair_of_matrices hN (LinearMap.toMatrix b b position)
    (LinearMap.toMatrix b b (momentum 1)) (Complex.I * ((1 : ℝ) : ℂ)) (by
      rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_sub, hcomm, map_smul,
        LinearMap.toMatrix_one])
  simp at h

end FromAxioms.CanonicalPair
