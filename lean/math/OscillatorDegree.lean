import math.MatrixOscillator

/-!
# Grading and conjugation on oscillator polynomials

Each homogeneous part of an infinitesimally invariant polynomial is
invariant. Transposing the matrix and conjugating the coefficients
preserves this symmetry and acts by ordinary coefficient conjugation
after diagonal restriction.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial
open scoped ComplexConjugate

variable {ι : Type} {n : ℕ}

theorem part_X (k : ℕ) (f : Poly ι) (i : ι) :
    homogeneousComponent (k+1) (f * X i) = homogeneousComponent k f * X i := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [add_mul, map_add, map_add, add_mul, hf, hg]
  | monomial s a =>
    rw [X, monomial_mul_monomial, homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl),
      homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl)]
    simp only [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff, ite_mul, monomial_mul_monomial, zero_mul]

theorem part_d (k : ℕ) (f : Poly ι) (i : ι) :
    homogeneousComponent k (pderiv i f) = pderiv i (homogeneousComponent (k+1) f) := by
  ext1 s
  simp [coeff_homogeneousComponent, coeff_pderiv, Finsupp.degree_single, ite_mul]

/-- Homogeneous induction that adds one oscillator at a time. -/
theorem by_degree {P : ℕ → Poly ι → Prop}
    (zero : ∀ k, P k 0) (const : ∀ c, P 0 (C c))
    (add : ∀ k f g, P k f → P k g → P k (f + g))
    (step : ∀ k f i, P k f → P (k+1) (f * X i))
    {k : ℕ} {f : Poly ι} (h : f.IsHomogeneous k) : P k f := by
  rw [← homogeneousComponent_eq_self h]
  clear h
  induction f using MvPolynomial.induction_on generalizing k with
  | C c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_C ι c)]
    split
    · subst k
      exact const c
    · exact zero k
  | add f g hf hg => rw [map_add]; exact add k _ _ hf hg
  | mul_X f i hf =>
    cases k with
    | zero => simp [const]
    | succ k => rw [part_X]; exact step k _ _ hf

theorem Invariant.part {f : Poly (Entry n)} (hf : Invariant f) (k : ℕ) :
    Invariant (homogeneousComponent k f) := by
  intro i j
  cases k with
  | zero => simp [generate]
  | succ k =>
    have h := congrArg (homogeneousComponent (k+1)) (hf i j)
    have e (a b : Entry n) :
        homogeneousComponent (k+1) (X a * pderiv b f) =
          X a * pderiv b (homogeneousComponent (k+1) f) := by
      rw [mul_comm, part_X, part_d, mul_comm]
    simpa only [generate, map_sum, map_sub, e, map_zero] using h

def dagger (e : ι → ι) : Poly ι →+* Poly ι :=
  (rename e).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

theorem dagger_X (e : ι → ι) (i : ι) : dagger e (X i) = X (e i) := by simp [dagger]

theorem dagger_C (e : ι → ι) (c : ℂ) : dagger e (C c) = C (conj c) := by simp [dagger]

theorem dagger_d {e : ι → ι} (he : Function.Injective e) (i : ι) (f : Poly ι) :
    dagger e (pderiv i f) = pderiv (e i) (dagger e f) := by
  simp only [dagger, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    pderiv_rename he, pderiv_map]

theorem Invariant.dagger_swap {f : Poly (Entry n)} (hf : Invariant f) :
    Invariant (dagger Prod.swap f) := by
  intro i j
  have h := congrArg (dagger Prod.swap) (hf j i)
  have inj : Function.Injective (Prod.swap : Entry n → Entry n) :=
    (show Function.Involutive (Prod.swap : Entry n → Entry n) from fun _ => rfl).injective
  simp only [generate, map_sum, map_sub, map_mul, dagger_X, dagger_d inj,
    Prod.swap_prod_mk, map_zero, Finset.sum_sub_distrib] at h
  rw [generate, Finset.sum_sub_distrib, sub_eq_zero, (sub_eq_zero.mp h)]

theorem restrict_dagger (f : Poly (Entry n)) :
    restrict (dagger Prod.swap f) = dagger id (restrict f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dagger_C, restrict]
  | add f g hf hg => simp [hf, hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, map_mul, h, dagger_X, Prod.swap_prod_mk, restrict_X,
      restrict_X]
    by_cases e : i = j
    · subst j
      simp [dagger_X]
    · simp [e, Ne.symm e]

theorem restrict_homogeneous {f : Poly (Entry n)} {k : ℕ} (h : f.IsHomogeneous k) :
    (restrict f).IsHomogeneous k := by
  unfold restrict
  simpa using h.aeval (fun a : Entry n => if a.1 = a.2 then (X a.1 : Poly (Fin n)) else 0)
    (n := 1) (fun a => by split <;> simp [isHomogeneous_X, isHomogeneous_zero])

end
end Theory.MatrixOscillator
