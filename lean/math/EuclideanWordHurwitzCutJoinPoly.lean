import math.EuclideanWordHurwitz

/-!
# The cut-and-join identity: polynomial facts

This file collects the facts about polynomials in `N` variables that the proof of the
cut-and-join identity (`EuclideanWordHurwitzCutJoin`) uses. Write `ϑ_a = x_a ∂/∂x_a` (`theta a`),
`E = ∑_a ϑ_a²` (`euler N`, defined in `EuclideanWordHurwitz` on monomials) and
`V = ∏_{i<j} (x_i - x_j)` (`vandermonde N`).

* `theta_mul`: `ϑ_a` obeys the product rule; `theta_prod` is the product rule for a finite product.
* `euler_monomial`, `euler_eq_sum_theta`: `E x^α = (∑_i α_i²) x^α` and `E = ∑_a ϑ_a ϑ_a`.
* `euler_mul`: `E (F G) = E F · G + F · E G + 2 ∑_a ϑ_a F · ϑ_a G`.
* `mul_cof`: for `i < j` the polynomial `cof i j`, the product of the other factors of `V`,
  satisfies `(x_i - x_j) · cof i j = V`.
* `sum_theta_vandermonde_mul`: `∑_c ϑ_c V · G_c = ∑_{i<j} cof i j · (x_i G_i - x_j G_j)`.
* `euler_vandermonde`: `E V = (∑_{j<N} j²) V`, because `V` is the determinant of the matrix
  `((-x_i)^j)` and every term of that determinant is a monomial whose exponents are
  `0, 1, …, N - 1` in some order.

Nothing here involves permutations of sheets or colourings, and the cut-and-join identity is not
proved in this file.
-/
namespace Theory.EuclideanWord.Hurwitz.CutJoinProof
noncomputable section
set_option autoImplicit false
open Equiv Finset MvPolynomial

/-! ## The operator `x_a ∂/∂x_a` -/

/-- The operator `ϑ_a = x_a ∂/∂x_a` on polynomials. It multiplies the monomial `x^α` by `α_a`
(`theta_monomial`). -/
def theta {N : ℕ} (a : Fin N) : Poly N →ₗ[ℚ] Poly N where
  toFun F := X a * pderiv a F
  map_add' F G := by rw [map_add, mul_add]
  map_smul' c F := by
    show X a * pderiv a (c • F) = c • (X a * pderiv a F)
    rw [Derivation.map_smul, mul_smul_comm]

theorem theta_apply {N : ℕ} (a : Fin N) (F : Poly N) : theta a F = X a * pderiv a F :=
  rfl

theorem theta_one {N : ℕ} (a : Fin N) : theta a (1 : Poly N) = 0 := by
  rw [theta_apply, pderiv_one, mul_zero]

/-- The product rule for `ϑ_a`. -/
theorem theta_mul {N : ℕ} (a : Fin N) (F G : Poly N) :
    theta a (F * G) = theta a F * G + F * theta a G := by
  rw [theta_apply, theta_apply, theta_apply, pderiv_mul]
  ring

/-- `ϑ_a x_i` is `x_a` if `i = a` and zero otherwise. -/
theorem theta_X {N : ℕ} (a i : Fin N) : theta a (X i : Poly N) = if i = a then X a else 0 := by
  rw [theta_apply]
  by_cases h : i = a
  · rw [ite_eq_left h, h, pderiv_X_self, mul_one]
  · rw [ite_eq_right h, pderiv_X_of_ne h, mul_zero]

/-- `ϑ_a` multiplies the monomial `x^α` by `α_a`. -/
theorem theta_monomial {N : ℕ} (a : Fin N) (α : Fin N →₀ ℕ) (c : ℚ) :
    theta a (monomial α c) = ((α a : ℕ) : ℚ) • monomial α c := by
  rw [theta_apply, X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul ℚ]

/-- The product rule for `ϑ_a` on a finite product. -/
theorem theta_prod {N : ℕ} {ι : Type*} [DecidableEq ι] (a : Fin N) (s : Finset ι)
    (f : ι → Poly N) :
    theta a (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * theta a (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, theta_one]
  | insert i₀ s hi ih =>
    rw [Finset.prod_insert hi, theta_mul, ih, Finset.sum_insert hi, Finset.erase_insert hi,
      Finset.mul_sum, mul_comm (theta a (f i₀))]
    congr 1
    refine Finset.sum_congr rfl fun i hi' => ?_
    have hne : i₀ ≠ i := fun h => hi (by rw [h]; exact hi')
    have hmem : i₀ ∉ s.erase i := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hmem, mul_assoc]

/-- `∑_c ϑ_c x_i · G_c = x_i G_i`. -/
theorem sum_theta_X_mul {N : ℕ} (i : Fin N) (G : Fin N → Poly N) :
    ∑ c, theta c (X i) * G c = X i * G i := by
  have h : ∀ c : Fin N, theta c (X i : Poly N) * G c = if i = c then X i * G i else 0 := by
    intro c
    rw [theta_X]
    by_cases hic : i = c
    · rw [ite_eq_left hic, ite_eq_left hic, hic]
    · rw [ite_eq_right hic, ite_eq_right hic, zero_mul]
  have h' : ∑ c, theta c (X i : Poly N) * G c = ∑ c, if i = c then X i * G i else 0 :=
    Finset.sum_congr rfl fun c _ => h c
  rw [h', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

/-! ## The operator `euler` -/

/-- `euler N` multiplies the monomial `x^α` by `∑_i α_i²`. -/
theorem euler_monomial (N : ℕ) (α : Fin N →₀ ℕ) (c : ℚ) :
    euler N (monomial α c) = (∑ i, ((α i : ℕ) : ℚ) ^ 2) • monomial α c := by
  have h1 : euler N (monomial α (1 : ℚ)) =
      (∑ i, ((α i : ℕ) : ℚ) ^ 2) • monomial α (1 : ℚ) := by
    have h := (basisMonomials (Fin N) ℚ).constr_basis ℚ
      (fun β : Fin N →₀ ℕ => (∑ i, ((β i : ℕ) : ℚ) ^ 2) • monomial β (1 : ℚ)) α
    exact h
  have h2 : (monomial α c : Poly N) = c • monomial α (1 : ℚ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2, map_smul, h1, smul_comm]

/-- `euler N = ∑_a ϑ_a ϑ_a`. -/
theorem euler_eq_sum_theta (N : ℕ) (F : Poly N) : euler N F = ∑ a, theta a (theta a F) := by
  have h : euler N = ∑ a : Fin N, theta a ∘ₗ theta a := by
    refine (basisMonomials (Fin N) ℚ).ext fun α => ?_
    show euler N (monomial α (1 : ℚ)) = (∑ a : Fin N, theta a ∘ₗ theta a) (monomial α (1 : ℚ))
    rw [euler_monomial, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.comp_apply, theta_monomial, map_smul, theta_monomial, smul_smul, sq]
  calc euler N F = (∑ a : Fin N, theta a ∘ₗ theta a) F := by rw [h]
    _ = ∑ a, (theta a ∘ₗ theta a) F := LinearMap.sum_apply _ _ _
    _ = ∑ a, theta a (theta a F) := rfl

/-- The second-order product rule for `euler N`. -/
theorem euler_mul (N : ℕ) (F G : Poly N) :
    euler N (F * G) = euler N F * G + F * euler N G + 2 * ∑ a, theta a F * theta a G := by
  have h : ∀ a : Fin N, theta a (theta a (F * G)) =
      theta a (theta a F) * G + F * theta a (theta a G) + 2 * (theta a F * theta a G) := by
    intro a
    rw [theta_mul, map_add, theta_mul, theta_mul]
    ring
  have h' : ∑ a, theta a (theta a (F * G)) = ∑ a, (theta a (theta a F) * G +
      F * theta a (theta a G) + 2 * (theta a F * theta a G)) :=
    Finset.sum_congr rfl fun a _ => h a
  rw [euler_eq_sum_theta, euler_eq_sum_theta N F, euler_eq_sum_theta N G, h',
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]

/-! ## The Vandermonde product -/

/-- The pairs `i < j` of variables. -/
def pairs (N : ℕ) : Finset (Σ _ : Fin N, Fin N) := univ.sigma fun i => Ioi i

theorem mem_pairs {N : ℕ} {i j : Fin N} (h : i < j) :
    (⟨i, j⟩ : Σ _ : Fin N, Fin N) ∈ pairs N :=
  Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr h⟩

theorem vandermonde_eq_prod_pairs (N : ℕ) :
    vandermonde N = ∏ x ∈ pairs N, (X x.1 - X x.2 : Poly N) :=
  Finset.prod_sigma' univ (fun i => Ioi i) fun i j => (X i - X j : Poly N)

/-- The Vandermonde product with the factor `x_i - x_j` left out (meant for `i < j`). -/
def cof {N : ℕ} (i j : Fin N) : Poly N :=
  ∏ x ∈ (pairs N).erase ⟨i, j⟩, (X x.1 - X x.2)

/-- For `i < j`, `(x_i - x_j) · cof i j` is the Vandermonde product. -/
theorem mul_cof {N : ℕ} {i j : Fin N} (h : i < j) :
    (X i - X j) * cof i j = vandermonde N := by
  have key := Finset.mul_prod_erase (pairs N) (fun x => (X x.1 - X x.2 : Poly N)) (mem_pairs h)
  rw [vandermonde_eq_prod_pairs]
  exact key

/-- `ϑ_a` of the Vandermonde product, by the product rule. -/
theorem theta_vandermonde {N : ℕ} (a : Fin N) :
    theta a (vandermonde N) = ∑ i : Fin N, ∑ j ∈ Ioi i, cof i j * theta a (X i - X j) := by
  rw [vandermonde_eq_prod_pairs, theta_prod]
  exact Finset.sum_sigma univ (fun i => Ioi i)
    fun x : (Σ _ : Fin N, Fin N) => cof x.1 x.2 * theta a (X x.1 - X x.2)

/-- `∑_c ϑ_c V · G_c = ∑_{i<j} cof i j · (x_i G_i - x_j G_j)`. -/
theorem sum_theta_vandermonde_mul {N : ℕ} (G : Fin N → Poly N) :
    ∑ c, theta c (vandermonde N) * G c =
      ∑ i : Fin N, ∑ j ∈ Ioi i, cof i j * (X i * G i - X j * G j) := by
  have key : ∀ i j : Fin N, ∑ c, cof i j * theta c (X i - X j) * G c =
      cof i j * (X i * G i - X j * G j) := by
    intro i j
    have h : ∀ c : Fin N, cof i j * theta c (X i - X j) * G c =
        cof i j * (theta c (X i) * G c) - cof i j * (theta c (X j) * G c) := by
      intro c
      rw [map_sub]
      ring
    have h' : ∑ c, cof i j * theta c (X i - X j) * G c =
        ∑ c, (cof i j * (theta c (X i) * G c) - cof i j * (theta c (X j) * G c)) :=
      Finset.sum_congr rfl fun c _ => h c
    rw [h', Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_theta_X_mul,
      sum_theta_X_mul, mul_sub]
  calc ∑ c, theta c (vandermonde N) * G c
      = ∑ c, ∑ i : Fin N, ∑ j ∈ Ioi i, cof i j * theta c (X i - X j) * G c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [theta_vandermonde, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ i : Fin N, ∑ c, ∑ j ∈ Ioi i, cof i j * theta c (X i - X j) * G c := Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j ∈ Ioi i, ∑ c, cof i j * theta c (X i - X j) * G c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j ∈ Ioi i, cof i j * (X i * G i - X j * G j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j

/-- The Vandermonde product is the determinant of the matrix `((-x_i)^j)`. -/
theorem vandermonde_eq_det (N : ℕ) :
    vandermonde N = (Matrix.vandermonde fun i : Fin N => -(X i : Poly N)).det := by
  rw [Matrix.det_vandermonde, vandermonde]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

/-- `euler N` multiplies the Vandermonde product by `∑_{j<N} j²`: each of its monomials has the
exponents `0, 1, …, N - 1` in some order. -/
theorem euler_vandermonde (N : ℕ) :
    euler N (vandermonde N) = (∑ j ∈ range N, (j : ℚ) ^ 2) • vandermonde N := by
  rw [vandermonde_eq_det, Matrix.det_apply', map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ i : Fin N, (-(X (σ i) : Poly N)) ^ (i : ℕ) =
      monomial (Finsupp.single (σ i) (i : ℕ)) ((-1 : ℚ) ^ (i : ℕ)) := by
    intro i
    have hc : (-1 : Poly N) ^ (i : ℕ) = C ((-1 : ℚ) ^ (i : ℕ)) := by
      rw [map_pow, map_neg, map_one]
    rw [neg_pow, X_pow_eq_monomial, hc, C_mul_monomial, mul_one]
  have hprod : ∏ i : Fin N, Matrix.vandermonde (fun i : Fin N => -(X i : Poly N)) (σ i) i =
      monomial (∑ i : Fin N, Finsupp.single (σ i) (i : ℕ))
        (∏ i : Fin N, (-1 : ℚ) ^ (i : ℕ)) := by
    rw [monomial_sum_prod]
    exact Finset.prod_congr rfl fun i _ => h1 i
  have hε : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Poly N) =
      C ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ)) :=
    (map_intCast (C : ℚ →+* Poly N) _).symm
  have hα : ∀ j : Fin N,
      (∑ i : Fin N, Finsupp.single (σ i) (i : ℕ)) j = ((σ.symm j : Fin N) : ℕ) := by
    intro j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (σ.symm j)]
    · rw [Equiv.apply_symm_apply, Finsupp.single_eq_same]
    · intro i _ hi
      refine Finsupp.single_eq_of_ne fun h => hi ?_
      rw [h, Equiv.symm_apply_apply]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum : ∑ j : Fin N, (((∑ i : Fin N, Finsupp.single (σ i) (i : ℕ)) j : ℕ) : ℚ) ^ 2 =
      ∑ j ∈ range N, (j : ℚ) ^ 2 := by
    have h5 : ∑ j : Fin N, (((∑ i : Fin N, Finsupp.single (σ i) (i : ℕ)) j : ℕ) : ℚ) ^ 2 =
        ∑ j : Fin N, (((σ.symm j : Fin N) : ℕ) : ℚ) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hα j]
    rw [h5, Equiv.sum_comp σ.symm (fun j : Fin N => ((j : ℕ) : ℚ) ^ 2),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℚ) ^ 2) N]
  rw [hprod, hε, C_mul_monomial, euler_monomial, hsum]

end
end Theory.EuclideanWord.Hurwitz.CutJoinProof
