import FromAxioms.QED
import FromAxioms.Maxwell

/-!
# The gauge principle and the Dirac current

The fields form a commutative real algebra with commuting partial derivatives, as
in `Maxwell`. Complex numbers enter through a homomorphism ι to constant fields.
The coupling c in the derivative D = ∂ - cA is i times the real charge.

* Local covariance determines the change in A for a nonzero coupling. The field of
  `Maxwell` is unchanged and appears in the commutator of the covariant derivatives.
* The minimally coupled Dirac equation transforms covariantly.
* The current is gauge invariant. Its conservation follows from the Dirac equation
  and conjugation, without imposing an independent equation on the adjoint spinor.
* The hypotheses can be met. On complex polynomials in the four coordinates,
  `example_maxwell_dirac` solves Dirac's and Maxwell's equations together for every real
  charge, with a massless spinor. There the coupling term of Dirac's equation vanishes, so the
  charge enters through Maxwell's equation only. `example_nonzero` shows that the spinor,
  its current and, for a nonzero charge, the field are not zero. A massive solution needs
  exponentials, which polynomials do not have.

This is classical field algebra. We use units ℏ = 1, the mostly positive metric and
the matrices of `Soft`. We choose the sign of the current so its time component is
the sum of squared amplitudes before multiplication by the charge.
-/

namespace FromAxioms.QEDGauge

open Matrix
open FromAxioms.Curvature (Commuting)
open FromAxioms.Maxwell (fieldStrength grad)

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-! ## A local phase and the electromagnetic potential -/

section Scalar

variable (δ : Fin n → Derivation ℝ A A)

/-- The derivative of a single component of a charged wave. -/
def cov (c : A) (P : Fin n → A) (μ : Fin n) (ψ : A) : A :=
  δ μ ψ - c * P μ * ψ

/-- The ordinary derivative commutes with multiplication by u precisely for a
constant multiplier in that direction. -/
theorem plain_derivative_iff (u : A) (μ : Fin n) :
    (∀ ψ, δ μ (u * ψ) = u * δ μ ψ) ↔ δ μ u = 0 := by
  constructor
  · intro h
    simpa using h 1
  · intro h ψ
    rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]

/-- A local phase u = exp(cχ) has logarithmic derivative c dχ. -/
def PhaseLaw (c χ u : A) : Prop := ∀ μ, δ μ u = c * δ μ χ * u

theorem gauge_covariant {c χ u : A} (hu : PhaseLaw δ c χ u) (P : Fin n → A)
    (μ : Fin n) (ψ : A) :
    cov δ c (P + grad δ χ) μ (u * ψ) = u * cov δ c P μ ψ := by
  simp only [cov, Derivation.leibniz, smul_eq_mul, hu μ, Pi.add_apply, grad]
  ring

/-- Among multiplicative corrections to the derivative the shift by a gradient
is forced once the charged phase is fixed. Both c and u must be invertible. -/
theorem gauge_principle {c χ u : A} (hc : IsUnit c) (hu : IsUnit u) (h : PhaseLaw δ c χ u)
    (P Q : Fin n → A) :
    (∀ μ ψ, cov δ c Q μ (u * ψ) = u * cov δ c P μ ψ) ↔ Q = P + grad δ χ := by
  constructor
  · intro hall
    funext μ
    have he := (hall μ 1).trans (gauge_covariant δ h P μ 1).symm
    simp only [cov, mul_one, sub_right_inj] at he
    exact hc.mul_left_cancel (hu.mul_right_cancel he)
  · rintro rfl
    exact gauge_covariant δ h P

/-- The same gradient shift leaves the Maxwell tensor fixed. -/
theorem field_unchanged (hδ : Commuting δ) (P : Fin n → A) (χ : A) :
    fieldStrength δ (P + grad δ χ) = fieldStrength δ P :=
  Maxwell.gauge_invariant δ hδ P χ

/-- **[Dμ,Dν] = -ie Fμν.** The product rules cancel every term containing a
derivative of the wave. -/
theorem cov_commutator (hδ : Commuting δ) (c : A) (hc : ∀ μ, δ μ c = 0)
    (P : Fin n → A) (μ ν : Fin n) (ψ : A) :
    cov δ c P μ (cov δ c P ν ψ) - cov δ c P ν (cov δ c P μ ψ) =
      -c * fieldStrength δ P μ ν * ψ := by
  simp only [cov, map_sub, Derivation.leibniz, smul_eq_mul, hc, Maxwell.fieldStrength_apply]
  rw [hδ μ ν ψ]
  ring

end Scalar

/-! ## The four-component wave -/

abbrev Spinor (A : Type*) := Fin 4 → A
abbrev Mat (A : Type*) := Matrix (Fin 4) (Fin 4) A

/-- Interpret the four complex matrices as constant fields. -/
def gamma (ι : ℂ →+* A) (μ : Fin 4) : Mat A := (Soft.gam μ).map ι

/-- A spinor-valued covariant derivative acts separately on each component. -/
def D (δ : Fin 4 → Derivation ℝ A A) (c : A) (P : Fin 4 → A) (μ : Fin 4)
    (ψ : Spinor A) : Spinor A := fun i => cov δ c P μ (ψ i)

/-- The minimally coupled first-order differential operator. -/
def dirac (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A) (c : A) (P : Fin 4 → A)
    (ψ : Spinor A) : Spinor A := ∑ μ, gamma ι μ *ᵥ D δ c P μ ψ

variable (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A)

theorem spinor_covariance {c χ u : A} (hu : PhaseLaw δ c χ u)
    (P : Fin 4 → A) (μ : Fin 4) (ψ : Spinor A) :
    D δ c (P + grad δ χ) μ (u • ψ) = u • D δ c P μ ψ := by
  funext i
  exact gauge_covariant δ hu P μ (ψ i)

theorem spinor_commutator (hδ : Commuting δ) (c : A) (hc : ∀ μ, δ μ c = 0)
    (P : Fin 4 → A) (μ ν : Fin 4) (ψ : Spinor A) :
    D δ c P μ (D δ c P ν ψ) - D δ c P ν (D δ c P μ ψ) =
      (-c * fieldStrength δ P μ ν) • ψ := by
  funext i
  exact cov_commutator δ hδ c hc P μ ν (ψ i)

theorem dirac_covariant {c χ u : A} (hu : PhaseLaw δ c χ u)
    (P : Fin 4 → A) (ψ : Spinor A) :
    dirac δ ι c (P + grad δ χ) (u • ψ) = u • dirac δ ι c P ψ := by
  simp only [dirac, spinor_covariance δ hu, Matrix.mulVec_smul, Finset.smul_sum]

/-- Solutions transform to solutions with the same mass. -/
theorem gauge_transformed_solution {c χ u : A} (hu : PhaseLaw δ c χ u)
    (P : Fin 4 → A) (m : A) (ψ : Spinor A) (hψ : dirac δ ι c P ψ = -m • ψ) :
    dirac δ ι c (P + grad δ χ) (u • ψ) = -m • (u • ψ) := by
  rw [dirac_covariant δ ι hu, hψ, smul_comm]

/-! ## Adjoint spinors -/

/-- In signature (-,+,+,+), use the matrix -γ⁰ in the adjoint so the time component
of the current is nonnegative. C acts by complex conjugation on each field. -/
def pair (C : A →+* A) (ψ φ : Spinor A) : A :=
  (C ∘ ψ) ⬝ᵥ ((-gamma ι 0) *ᵥ φ)

def current (C : A →+* A) (ψ : Spinor A) (μ : Fin 4) : A :=
  pair ι C ψ (gamma ι μ *ᵥ ψ)

/-- The constant matrices are skew-adjoint for the Dirac pairing. -/
theorem gamma_adjoint (μ : Fin 4) :
    (Soft.gam μ)ᴴ * (-Soft.g0) = -((-Soft.g0) * Soft.gam μ) := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [Soft.gam, Soft.g0, Soft.g1, Soft.g2, Soft.g3, Matrix.mul_apply, Fin.sum_univ_four]

variable (C : A →+* A)

omit [Algebra ℝ A] in
theorem gamma_adjoint_fields (hC : ∀ z, C (ι z) = ι (star z)) (μ : Fin 4) :
    ((gamma ι μ).map C)ᵀ * (-gamma ι 0) = -((-gamma ι 0) * gamma ι μ) := by
  have he : ((gamma ι μ).map C)ᵀ = ((Soft.gam μ)ᴴ).map ι := by
    ext i j
    exact hC _
  have h := congrArg (fun M : QED.DiracMat => M.map ι) (gamma_adjoint μ)
  simp only [Matrix.map_mul, Matrix.map_neg ι (map_neg ι)] at h
  rw [he]
  exact h

omit [Algebra ℝ A] in
theorem pair_adjoint (hC : ∀ z, C (ι z) = ι (star z)) (μ : Fin 4) (ψ φ : Spinor A) :
    pair ι C (gamma ι μ *ᵥ ψ) φ = -pair ι C ψ (gamma ι μ *ᵥ φ) := by
  have hm : C ∘ (gamma ι μ *ᵥ ψ) = (gamma ι μ).map C *ᵥ (C ∘ ψ) :=
    funext (RingHom.map_mulVec C (gamma ι μ) ψ)
  calc pair ι C (gamma ι μ *ᵥ ψ) φ =
      (C ∘ ψ) ⬝ᵥ (((gamma ι μ).map C)ᵀ *ᵥ ((-gamma ι 0) *ᵥ φ)) := by
        rw [pair, hm, Matrix.dotProduct_mulVec (C ∘ ψ), Matrix.vecMul_transpose]
    _ = -pair ι C ψ (gamma ι μ *ᵥ φ) := by
      rw [Matrix.mulVec_mulVec, gamma_adjoint_fields ι C hC, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, dotProduct_neg, pair]

omit [Algebra ℝ A] in
theorem pair_smul_left (u : A) (ψ φ : Spinor A) :
    pair ι C (u • ψ) φ = C u * pair ι C ψ φ := by
  have h : C ∘ (u • ψ) = C u • (C ∘ ψ) := by
    funext i
    exact map_mul C u (ψ i)
  rw [pair, h, smul_dotProduct, smul_eq_mul, pair]

omit [Algebra ℝ A] in
theorem pair_smul_right (u : A) (ψ φ : Spinor A) :
    pair ι C ψ (u • φ) = u * pair ι C ψ φ := by
  rw [pair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, pair]

omit [Algebra ℝ A] in
/-- The phase of a field disappears from its current. -/
theorem current_gauge_invariant (u : A) (hu : C u * u = 1) (ψ : Spinor A) :
    current ι C (u • ψ) = current ι C ψ := by
  funext μ
  rw [current, Matrix.mulVec_smul, pair_smul_left, pair_smul_right, ← mul_assoc,
    hu, one_mul, current]

omit [Algebra ℝ A] in
/-- With the chosen sign, charge density before multiplication by the charge
is the ordinary sum of conjugate products. -/
theorem time_component (ψ : Spinor A) :
    current ι C ψ 0 = ∑ i, C (ψ i) * ψ i := by
  have h : -gamma ι 0 * gamma ι 0 = 1 := by
    change -(Soft.g0.map ι) * Soft.g0.map ι = 1
    rw [neg_mul, ← Matrix.map_mul, Soft.g00, Matrix.map_neg ι (map_neg ι),
      Matrix.map_one ι (map_zero ι) (map_one ι), neg_neg]
  rw [current, pair, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rfl

/-! ## Product rule and the conserved source -/

/-- Both terms in D pass through a constant spin matrix. -/
theorem D_mulVec (c : A) (P : Fin 4 → A) (μ : Fin 4) (M : Mat A)
    (hM : ∀ i j, δ μ (M i j) = 0) (ψ : Spinor A) :
    D δ c P μ (M *ᵥ ψ) = M *ᵥ D δ c P μ ψ := by
  funext i
  simp only [D, cov, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    hM, mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem D_gamma (hι : ∀ μ z, δ μ (ι z) = 0) (c : A) (P : Fin 4 → A)
    (μ ν : Fin 4) (ψ : Spinor A) :
    D δ c P μ (gamma ι ν *ᵥ ψ) = gamma ι ν *ᵥ D δ c P μ ψ :=
  D_mulVec δ c P μ _ (fun _ _ => hι μ _) ψ

/-- The gauge terms cancel between the wave and its complex conjugate. -/
theorem pair_derivative (hι : ∀ μ z, δ μ (ι z) = 0) (hC : ∀ μ z, δ μ (C z) = C (δ μ z))
    (c : A) (hc : C c = -c) (P : Fin 4 → A) (hP : ∀ μ, C (P μ) = P μ)
    (μ : Fin 4) (ψ φ : Spinor A) :
    δ μ (pair ι C ψ φ) =
      pair ι C (D δ c P μ ψ) φ + pair ι C ψ (D δ c P μ φ) := by
  have hM : ∀ i j, δ μ ((-gamma ι 0) i j) = 0 := by
    intro i j
    rw [Matrix.neg_apply, map_neg, gamma, Matrix.map_apply, hι, neg_zero]
  unfold pair
  rw [← D_mulVec δ c P μ _ hM φ]
  simp only [dotProduct, map_sum, Function.comp_apply, D, cov, Derivation.leibniz, hC,
    smul_eq_mul, map_sub, map_mul, hP, hc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Algebra ℝ A] in
theorem pair_sum_left (ψ : Fin 4 → Spinor A) (φ : Spinor A) :
    pair ι C (∑ i, ψ i) φ = ∑ i, pair ι C (ψ i) φ := by
  have he : C ∘ (∑ i, ψ i) = ∑ i, C ∘ ψ i := by
    funext j
    simp [Finset.sum_apply]
  simp only [pair, he, sum_dotProduct]

omit [Algebra ℝ A] in
theorem pair_sum_right (ψ : Spinor A) (φ : Fin 4 → Spinor A) :
    pair ι C ψ (∑ i, φ i) = ∑ i, pair ι C ψ (φ i) := by
  simp only [pair, Matrix.mulVec_sum, dotProduct_sum]

/-- A divergence identity valid even away from solutions of the field equation. -/
theorem current_divergence (hι : ∀ μ z, δ μ (ι z) = 0) (hC : ∀ μ z, δ μ (C z) = C (δ μ z))
    (hcomp : ∀ z, C (ι z) = ι (star z)) (c : A) (hc : C c = -c)
    (P : Fin 4 → A) (hP : ∀ μ, C (P μ) = P μ) (ψ : Spinor A) :
    ∑ μ, δ μ (current ι C ψ μ) =
      -pair ι C (dirac δ ι c P ψ) ψ + pair ι C ψ (dirac δ ι c P ψ) := by
  simp only [current, pair_derivative δ ι C hι hC c hc P hP, D_gamma δ ι hι,
    dirac, pair_sum_left, pair_sum_right, pair_adjoint ι C hcomp, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_neg]

/-- **Conservation of the Dirac current.** A real mass and potential and a purely
imaginary coupling c = ie suffice. No Maxwell equation is used. -/
theorem current_conserved (hι : ∀ μ z, δ μ (ι z) = 0) (hC : ∀ μ z, δ μ (C z) = C (δ μ z))
    (hcomp : ∀ z, C (ι z) = ι (star z)) (c : A) (hc : C c = -c)
    (P : Fin 4 → A) (hP : ∀ μ, C (P μ) = P μ) (m : A) (hm : C m = m)
    (ψ : Spinor A) (hψ : dirac δ ι c P ψ = -m • ψ) :
    ∑ μ, δ μ (current ι C ψ μ) = 0 := by
  rw [current_divergence δ ι C hι hC hcomp c hc P hP, hψ, pair_smul_left, pair_smul_right,
    map_neg, hm, neg_add_cancel]

/-! ## The current as a source for Maxwell's equation -/

open FromAxioms.Curvature (flat flat_apply flat_mul_flat)

/-- The Maxwell file uses a lower index. The coefficient r allows either sign
convention for the source. -/
def source (r : ℝ) (ψ : Spinor A) : Spinor A := r • (flat *ᵥ current ι C ψ)

theorem raise_source (r : ℝ) (ψ : Spinor A) :
    flat *ᵥ source ι C r ψ = r • current ι C ψ := by
  rw [source, Matrix.mulVec_smul, Matrix.mulVec_mulVec, flat_mul_flat, Matrix.one_mulVec]

/-- The Dirac equation implies exactly the source constraint used in `Maxwell`.
Here the charge, mass and overall source coefficient are real numbers. -/
theorem dirac_source_conserved (hι : ∀ μ z, δ μ (ι z) = 0)
    (hC : ∀ μ z, δ μ (C z) = C (δ μ z)) (hcomp : ∀ z, C (ι z) = ι (star z))
    (e m r : ℝ) (P : Fin 4 → A) (hP : ∀ μ, C (P μ) = P μ)
    (ψ : Spinor A) (hψ : dirac δ ι (ι (Complex.I * e)) P ψ = -ι m • ψ) :
    Maxwell.covDiv δ 0 flat (source ι C r ψ) = 0 := by
  have hs : (flat : Mat A)ᵀ = flat := by
    ext i j
    rw [Matrix.transpose_apply, flat_apply, flat_apply, Curvature.eta_comm]
  have hc : C (ι (Complex.I * e)) = -ι (Complex.I * e) := by simp [hcomp]
  have hm : C (ι m) = ι m := by simp [hcomp]
  have h := current_conserved δ ι C hι hC hcomp _ hc P hP _ hm ψ hψ
  have hraise : ∀ μ, ∑ d, flat μ d * source ι C r ψ d = r • current ι C ψ μ :=
    fun μ => congrFun (raise_source ι C r ψ) μ
  rw [Maxwell.covDiv_eq δ 0 flat flat Maxwell.zero_torsion_free hs flat_mul_flat
    (Maxwell.zero_compatible_flat δ)]
  simp only [hraise, Pi.zero_apply, Matrix.trace_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Derivation.map_smul, ← Finset.smul_sum, h, smul_zero]

/-- With A₀ = -Φ and D = ∂ - ieA, the mostly positive metric gives
∂ᵃFₐᵦ = -e jᵦ. This choice gives the usual positive Gauss source for β = 0. -/
def MaxwellDirac (e m : ℝ) (P : Fin 4 → A) (ψ : Spinor A) : Prop :=
  dirac δ ι (ι (Complex.I * e)) P ψ = -ι m • ψ ∧
    Maxwell.current δ 0 flat (fieldStrength δ P) = source ι C (-e) ψ

/-- Both equations transform together under a local unit phase. -/
theorem maxwell_dirac_gauge (hδ : Commuting δ) (e m : ℝ) (P : Fin 4 → A) (ψ : Spinor A)
    (χ u : A) (hu : PhaseLaw δ (ι (Complex.I * e)) χ u) (hc : C u * u = 1)
    (h : MaxwellDirac δ ι C e m P ψ) :
    MaxwellDirac δ ι C e m (P + grad δ χ) (u • ψ) := by
  refine ⟨gauge_transformed_solution δ ι hu P _ ψ h.1, ?_⟩
  rw [field_unchanged δ hδ, source, current_gauge_invariant ι C u hc]
  exact h.2

/-! ## The hypotheses can be met by a field that is not zero -/

section Example

open MvPolynomial

/-- Complex polynomials in the four coordinates of spacetime. -/
abbrev Poly := MvPolynomial (Fin 4) ℂ

/-- The four partial derivatives, as derivations over the real numbers. -/
noncomputable def polyD (μ : Fin 4) : Derivation ℝ Poly Poly :=
  (pderiv μ : Derivation ℂ Poly Poly).restrictScalars ℝ

theorem polyD_apply (μ : Fin 4) (f : Poly) : polyD μ f = pderiv μ f := rfl

/-- Complex numbers as constant polynomials. -/
noncomputable def polyConst : ℂ →+* Poly := MvPolynomial.C

/-- Complex conjugation, applied to every coefficient. -/
noncomputable def polyConj : Poly →+* Poly := MvPolynomial.map (starRingEnd ℂ)

/-- The partial derivatives commute. -/
theorem polyD_commuting : Commuting polyD := by
  intro i j f
  simp only [polyD_apply]
  have h : ⁅(pderiv i : Derivation ℂ Poly Poly), (pderiv j : Derivation ℂ Poly Poly)⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    have h1 : ∀ a b : Fin 4, pderiv a (pderiv b (X k : Poly)) = 0 := by
      intro a b
      rw [pderiv_X]
      simp only [Pi.single_apply]
      split_ifs <;> simp
    rw [Derivation.commutator_apply, h1, h1]
    simp
  have h2 := DFunLike.congr_fun h f
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.mp h2

/-- Constants have no derivative. -/
theorem polyD_const (μ : Fin 4) (z : ℂ) : polyD μ (polyConst z) = 0 := pderiv_C

/-- Conjugation commutes with the derivatives. -/
theorem polyD_conj (μ : Fin 4) (f : Poly) : polyD μ (polyConj f) = polyConj (polyD μ f) :=
  pderiv_map

/-- Conjugation acts on constants as complex conjugation. -/
theorem polyConj_const (z : ℂ) : polyConj (polyConst z) = polyConst (star z) := map_C _ _

/-- A constant spinor with one nonzero entry. Its current is `(1, 0, 0, -1)`
(`example_current`), a massless electron moving in the -z direction. It is killed by
`γ⁰ + γ³`, so the coupling to `examplePotential` drops out of Dirac's equation. -/
noncomputable def exampleSpinor : Spinor Poly := ![1, 0, 0, 0]

/-- A potential along the light-like direction `(1, 0, 0, 1)` that grows as the square of the
coordinate x. Its field is not zero, and its divergence is the current of `exampleSpinor`
times the charge. -/
noncomputable def examplePotential (e : ℝ) : Fin 4 → Poly :=
  ![(e / 2) • X 1 ^ 2, 0, 0, (e / 2) • X 1 ^ 2]

/-- The current of the example spinor. Its density is one. -/
theorem example_current :
    current polyConst polyConj exampleSpinor = ![1, 0, 0, -1] := by
  funext μ
  fin_cases μ <;>
    simp [current, pair, exampleSpinor, gamma, Soft.gam, Soft.g0, Soft.g1, Soft.g2, Soft.g3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, polyConj, polyConst]

/-- **The coupled equations have a solution for every value of the charge.** For each real
`e`, the massless example spinor and the example potential solve Dirac's equation with the
coupling `i e` and Maxwell's equation with the Dirac current as source. On this solution the
coupling term of Dirac's equation vanishes, so the charge enters through Maxwell's equation
only. -/
theorem example_maxwell_dirac (e : ℝ) :
    MaxwellDirac polyD polyConst polyConj e 0 (examplePotential e) exampleSpinor := by
  constructor
  · funext i
    fin_cases i <;>
      simp [dirac, D, cov, gamma, Soft.gam, Soft.g0, Soft.g1, Soft.g2, Soft.g3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, exampleSpinor, examplePotential,
        polyConst]
  · have h2 : ∀ i : Fin 4, pderiv i (2 : Poly) = 0 := fun i => by
      rw [← map_ofNat (MvPolynomial.C : ℂ →+* Poly) 2, pderiv_C]
    have h2' : (2 : ℝ) • (1 : Poly) = 2 := by rw [two_smul, one_add_one_eq_two]
    funext d
    rw [source, example_current]
    fin_cases d <;>
      simp [Maxwell.current, Curvature.divergence, Curvature.nablaLow, Curvature.dMat,
        Curvature.flat_apply, Fin.sum_univ_four, examplePotential, polyD_apply, pderiv_X,
        Matrix.mulVec, dotProduct, Forces.eta, Forces.sgn, Pi.single_apply, h2]
    all_goals
      rw [← h2', smul_smul]
      congr 1
      ring

/-- The example is not empty: the spinor and its current are not zero, and for a nonzero
charge neither is the field. -/
theorem example_nonzero (e : ℝ) (he : e ≠ 0) :
    exampleSpinor ≠ 0 ∧ current polyConst polyConj exampleSpinor ≠ 0 ∧
      fieldStrength polyD (examplePotential e) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrFun h 0
    simp [exampleSpinor] at h0
  · have h0 := congrFun h 0
    simp [example_current] at h0
  · have h10 := congrFun (congrFun h 1) 0
    have hv := congrArg (MvPolynomial.eval fun _ => (1 : ℂ)) h10
    simp [examplePotential, polyD_apply, pderiv_X, Algebra.smul_def] at hv
    exact he hv

/-- The current of the example is conserved, as `current_conserved` says. All of its
hypotheses are met, with the coupling `i e`. -/
theorem example_current_conserved (e : ℝ) :
    ∑ μ, polyD μ (current polyConst polyConj exampleSpinor μ) = 0 := by
  have hP : ∀ μ, polyConj (examplePotential e μ) = examplePotential e μ := by
    intro μ
    fin_cases μ <;> simp [examplePotential, polyConj, Algebra.smul_def, map_ofNat]
  exact current_conserved polyD polyConst polyConj (fun μ z => polyD_const μ z)
    polyD_conj polyConj_const _ (by rw [polyConj_const]; simp) (examplePotential e) hP
    (polyConst (0 : ℝ)) (by rw [polyConj_const]; simp) exampleSpinor
    (example_maxwell_dirac e).1

/-- The hypotheses of `maxwell_dirac_gauge` are met: a constant phase of -1 carries the
example solution to a solution. -/
theorem example_gauge (e : ℝ) :
    MaxwellDirac polyD polyConst polyConj e 0 (examplePotential e + grad polyD 0)
      ((-1 : Poly) • exampleSpinor) :=
  maxwell_dirac_gauge polyD polyConst polyConj polyD_commuting e 0 _ _ 0 (-1)
    (fun μ => by simp) (by simp) (example_maxwell_dirac e)

end Example

end FromAxioms.QEDGauge
