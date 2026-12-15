import FromAxioms.QEDGauge

/-!
# Minimal coupling: the square of the Dirac operator

We square the full first-order operator. The six mixed pairs of derivatives
produce the six components of the same field tensor as in Maxwell's equation
(`dirac_square`). That is all this file proves.

Not yet proved here: in a uniform magnetic field along z, in the symmetric gauge, the
linear magnetic term of the squared equation contains the orbital generator Lz and twice
the spin generator Sz, which is the value g = 2, with a quadratic term beside it. That
step is the classical result of Dirac (1928), and it is the open item of the g = 2 box.
No anomalous magnetic moment from quantum loops is computed here either.
-/

namespace FromAxioms.QEDMagnetic

open Matrix
open FromAxioms.Curvature (Commuting)
open FromAxioms.Maxwell (fieldStrength)
open FromAxioms.QEDGauge

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A)

/-! ## The square of the covariant Dirac operator -/

theorem D_sum (c : A) (P : Fin 4 → A) (μ : Fin 4) (v : Fin 4 → Spinor A) :
    D δ c P μ (∑ i, v i) = ∑ i, D δ c P μ (v i) := by
  funext j
  simp only [D, cov, Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]

theorem D_const (c : A) (P : Fin 4 → A) (μ : Fin 4) (a : A) (ha : δ μ a = 0)
    (ψ : Spinor A) : D δ c P μ (a • ψ) = a • D δ c P μ ψ := by
  funext i
  simp only [D, cov, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, ha]
  ring

/-- A solution of the first-order equation obeys the squared equation. -/
theorem squared_solution (c : A) (P : Fin 4 → A) (m : A) (hm : ∀ μ, δ μ m = 0)
    (ψ : Spinor A) (hψ : dirac δ ι c P ψ = -m • ψ) :
    dirac δ ι c P (dirac δ ι c P ψ) = (m ^ 2) • ψ := by
  have h : dirac δ ι c P (-m • ψ) = -m • dirac δ ι c P ψ := by
    unfold dirac
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [D_const δ c P μ (-m) (by rw [map_neg, hm, neg_zero]), Matrix.mulVec_smul]
  rw [hψ, h, hψ, smul_smul, neg_mul_neg, sq]

/-- Each term before grouping by the unordered pair of indices. -/
def term (c : A) (P : Fin 4 → A) (ψ : Spinor A) (μ ν : Fin 4) : Spinor A :=
  (gamma ι μ * gamma ι ν) *ᵥ D δ c P μ (D δ c P ν ψ)

theorem dirac_square_expansion (hι : ∀ μ z, δ μ (ι z) = 0) (c : A) (P : Fin 4 → A)
    (ψ : Spinor A) :
    dirac δ ι c P (dirac δ ι c P ψ) = ∑ μ, ∑ ν, term δ ι c P ψ μ ν := by
  simp only [dirac, D_sum, D_gamma δ ι hι, Matrix.mulVec_sum, Matrix.mulVec_mulVec, term]

omit [Algebra ℝ A] in
theorem gamma_anti {μ ν : Fin 4} (h : μ ≠ ν) :
    gamma ι μ * gamma ι ν = -(gamma ι ν * gamma ι μ) := by
  rw [gamma, gamma, ← Matrix.map_mul, QED.gamma_anti Soft.gam Soft.gam_clifford h,
    Matrix.map_neg ι (map_neg ι), Matrix.map_mul]

omit [Algebra ℝ A] in
theorem gamma_diag (μ : Fin 4) :
    gamma ι μ * gamma ι μ = if μ = 0 then -1 else 1 := by
  rw [gamma, ← Matrix.map_mul]
  fin_cases μ <;> simp [Soft.gam, Soft.g00, Soft.g11, Soft.g22, Soft.g33,
    Matrix.map_neg ι (map_neg ι), Matrix.map_one ι (map_zero ι) (map_one ι)]

theorem diagonal_term (c : A) (P : Fin 4 → A) (ψ : Spinor A) (μ : Fin 4) :
    term δ ι c P ψ μ μ =
      if μ = 0 then -D δ c P μ (D δ c P μ ψ) else D δ c P μ (D δ c P μ ψ) := by
  rw [term, gamma_diag]
  split
  · rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  · rw [Matrix.one_mulVec]

/-- A pair of distinct directions contributes the commutator [Dμ,Dν]. -/
theorem mixed_terms (hδ : Commuting δ) (c : A) (hc : ∀ μ, δ μ c = 0)
    (P : Fin 4 → A) (ψ : Spinor A) {μ ν : Fin 4} (hne : μ ≠ ν) :
    term δ ι c P ψ μ ν + term δ ι c P ψ ν μ =
      (-c * fieldStrength δ P μ ν) • ((gamma ι μ * gamma ι ν) *ᵥ ψ) := by
  rw [term, term, gamma_anti ι hne.symm, Matrix.neg_mulVec, ← sub_eq_add_neg,
    ← Matrix.mulVec_sub, spinor_commutator δ hδ c hc, Matrix.mulVec_smul]

/-- The scalar covariant wave operator, component by component. -/
def wave (c : A) (P : Fin 4 → A) (ψ : Spinor A) : Spinor A :=
  -D δ c P 0 (D δ c P 0 ψ) + D δ c P 1 (D δ c P 1 ψ) +
    D δ c P 2 (D δ c P 2 ψ) + D δ c P 3 (D δ c P 3 ψ)

/-- The six independent entries of the field tensor in the Clifford basis. -/
def fieldTerm (c : A) (P : Fin 4 → A) (ψ : Spinor A) (μ ν : Fin 4) : Spinor A :=
  (-c * fieldStrength δ P μ ν) • ((gamma ι μ * gamma ι ν) *ᵥ ψ)

theorem dirac_square (hδ : Commuting δ) (hι : ∀ μ z, δ μ (ι z) = 0)
    (c : A) (hc : ∀ μ, δ μ c = 0) (P : Fin 4 → A) (ψ : Spinor A) :
    dirac δ ι c P (dirac δ ι c P ψ) =
      wave δ c P ψ + fieldTerm δ ι c P ψ 0 1 + fieldTerm δ ι c P ψ 0 2 +
      fieldTerm δ ι c P ψ 0 3 + fieldTerm δ ι c P ψ 2 3 +
      fieldTerm δ ι c P ψ 3 1 + fieldTerm δ ι c P ψ 1 2 := by
  have h : ∀ μ ν, μ ≠ ν →
      fieldTerm δ ι c P ψ μ ν = term δ ι c P ψ μ ν + term δ ι c P ψ ν μ :=
    fun _ _ hne => (mixed_terms δ ι hδ c hc P ψ hne).symm
  rw [dirac_square_expansion δ ι hι, h 0 1 (by decide), h 0 2 (by decide),
    h 0 3 (by decide), h 2 3 (by decide), h 3 1 (by decide), h 1 2 (by decide)]
  simp only [Fin.sum_univ_four, diagonal_term, wave, ↓reduceIte, Fin.isValue,
    Fin.reduceEq]
  abel

end FromAxioms.QEDMagnetic
