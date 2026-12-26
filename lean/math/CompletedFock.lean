import math.QuantumField
import math.DiagonalEnergy

/-!
# Completing the bosonic polynomials

A monomial has squared norm equal to the product of the occupation
factorials. In this normalization multiplication is adjoint to
differentiation. The resulting finite-particle vectors are dense in ℓ².
-/

namespace Theory.CompletedFock

open DiagonalEnergy QuantumField MvPolynomial Complex
open scoped InnerProductSpace
noncomputable section

abbrev Hilbert (M : Type*) := Space (M →₀ ℕ)

variable {M : Type*} [Fintype M]

def weight (s : M →₀ ℕ) : ℝ := ∏ i, ((s i).factorial : ℝ)

theorem weight_pos (s : M →₀ ℕ) : 0 < weight s :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem weight_succ (s : M →₀ ℕ) (i : M) :
    weight (s + Finsupp.single i 1) = weight s * (s i + 1 : ℝ) := by
  classical
  unfold weight
  calc
    _ = ∏ j, (((s j).factorial : ℝ) * if j = i then (s j : ℝ) + 1 else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [Nat.factorial_succ, mul_comm]
      · simp [Finsupp.single_eq_of_ne h, h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

/-- The occupation amplitudes in the orthonormal basis. -/
def embed : Fock M →ₗ[ℂ] Hilbert M where
  toFun f := ⟨fun s => (Real.sqrt (weight s) : ℂ) * f.coeff s, by
    apply Memℓp.of_exponent_ge (q := 0) _ (by simp)
    apply memℓp_zero
    refine f.support.finite_toSet.subset fun s hs => mem_support_iff.mpr fun h => hs ?_
    simp only [h, mul_zero]⟩
  map_add' f g := by
    apply lp.ext
    funext s
    change (_ : ℂ) * (f + g).coeff s = _ * f.coeff s + _ * g.coeff s
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext
    funext s
    change (_ : ℂ) * (c • f).coeff s = c * (_ * f.coeff s)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm]

theorem amplitude (f : Fock M) (s : M →₀ ℕ) :
    embed f s = (Real.sqrt (weight s) : ℂ) * f.coeff s := rfl

theorem injective : Function.Injective (embed (M := M)) := by
  intro f g h
  apply MvPolynomial.ext
  intro s
  have hpos := Real.sqrt_pos.2 (weight_pos s)
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hpos.ne') (congrArg (fun a : Hilbert M => a s) h)

theorem monomial_ket [DecidableEq M] (s : M →₀ ℕ) (c : ℂ) :
    embed (monomial s c) = ket s ((Real.sqrt (weight s) : ℂ) * c) := by
  apply lp.ext
  funext i
  by_cases h : i = s
  · subst i
    simp [amplitude, coeff_monomial, ket]
  · simp [amplitude, coeff_monomial, ket, lp.single_apply, h, Ne.symm h]

theorem dense_particles :
    Dense (LinearMap.range (embed (M := M)) : Set (Hilbert M)) := by
  classical
  apply dense_of_kets
  intro s z
  refine ⟨monomial s (z / (Real.sqrt (weight s) : ℂ)), ?_⟩
  rw [monomial_ket, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (Real.sqrt_pos.2 (weight_pos s)).ne')]

theorem against_monomial (f : Fock M) (s : M →₀ ℕ) (c : ℂ) :
    ⟪embed (monomial s c), embed f⟫_ℂ = weight s * star c * f.coeff s := by
  classical
  rw [monomial_ket, ket, lp.inner_single_left, amplitude, RCLike.inner_apply]
  have hw : (Real.sqrt (weight s) : ℂ) ^ 2 = weight s := by
    exact_mod_cast Real.sq_sqrt (weight_pos s).le
  simp only [map_mul, star_def, conj_ofReal]
  linear_combination (starRingEnd ℂ c * f.coeff s) * hw

/-- Particle creation and annihilation are formal adjoints on this dense domain. -/
theorem ladder_adjoint (i : M) (f g : Fock M) :
    ⟪embed (fockRaise i f), embed g⟫_ℂ = ⟪embed f, embed (fockLower i g)⟫_ℂ := by
  induction f using MvPolynomial.induction_on' with
  | add f k hf hk => simp only [map_add, inner_add_left, hf, hk]
  | monomial s c =>
    rw [fockRaise_apply, X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1),
      against_monomial, against_monomial, weight_succ, fockLower_apply, coeff_pderiv]
    push_cast
    ring

variable (ω : M → ℝ)

abbrev H := energy (level ω)

abbrev algebraic := modeEnergy ω fockLower fockRaise

theorem coefficients (f : Fock M) :
    (fun s => (level ω s : ℂ) * embed f s) = ⇑(embed (algebraic ω f)) := by
  funext s
  simp only [amplitude, algebraic, fock_energy_coeff, mul_left_comm]

theorem finite_energy (f : Fock M) : embed f ∈ (H ω).domain := by
  change Memℓp (fun s => (level ω s : ℂ) * embed f s) 2
  rw [coefficients]
  exact (lp.memℓp (embed _))

theorem extends_polynomials (f : Fock M) :
    H ω ⟨embed f, finite_energy ω f⟩ = embed (algebraic ω f) :=
  lp.ext (coefficients ω f)

end
end Theory.CompletedFock
