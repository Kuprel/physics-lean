import math.MatrixOscillator
import math.PlaneGaussian

/-!
# Resolving a Fock coordinate by complex evaluation

Replace one variable by a complex number and retain the remaining
oscillators with their factorial inner product. Integration over this
complex number recovers the original scalar product.
-/
namespace Theory.FockSlice
noncomputable section
set_option autoImplicit false
open MeasureTheory MvPolynomial QuantumField CompletedFock
open Real (pi)
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} [DecidableEq ι]

def slice (i : ι) (z : ℂ) : Fock ι →ₐ[ℂ] Fock ι :=
  aeval (fun j => if j = i then C z else X j)

theorem slice_X (i j : ι) (z : ℂ) :
    slice i z (X j) = if j = i then C z else X j := by simp [slice]

theorem slice_C (i : ι) (z c : ℂ) : slice i z (C c) = C c := by simp [slice]

theorem front (i : ι) (d : ι →₀ ℕ) (c : ℂ) :
    monomial d c = X i ^ d i * monomial (d.erase i) c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  congr 2
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Finsupp.single_eq_of_ne h, Finsupp.erase_ne h]

theorem fixed {i : ι} {d : ι →₀ ℕ} (h : d i = 0) (z c : ℂ) :
    slice i z (monomial d c) = monomial d c := by
  rw [monomial_eq, map_mul, slice_C, Finsupp.prod, map_prod]
  apply congrArg (C c * ·)
  apply Finset.prod_congr rfl
  intro j hj
  have e : j ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.mp hj) h
  rw [map_pow, slice_X, ite_eq_right e]

theorem slice_monomial (i : ι) (z : ℂ) (d : ι →₀ ℕ) (c : ℂ) :
    slice i z (monomial d c) = z ^ d i • monomial (d.erase i) c := by
  rw [front i d c, map_mul, map_pow, fixed Finsupp.erase_same, slice_X, ite_eq_left rfl,
    MvPolynomial.smul_eq_C_mul, map_pow]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem weight_split (i : ι) (d : ι →₀ ℕ) :
    weight d = ((d i).factorial : ℝ) * weight (d.erase i) := by
  have h (_ : ι) : (↑(Nat.factorial 0) : ℝ) = 1 := by simp
  let g : ι → ℕ → ℝ := fun _ k => (k.factorial : ℝ)
  have e := d.mul_prod_erase' i g h
  rw [Finsupp.prod_fintype _ g h, Finsupp.prod_fintype _ g h] at e
  exact e.symm

theorem continuous_slice (i : ι) (p : Fock ι) :
    Continuous (fun z => embed (slice i z p)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial d c =>
    simp only [slice_monomial, map_smul]
    exact (continuous_id.pow _).smul continuous_const

def atPoint (i : ι) (p q : Fock ι) (z : ℂ) : ℂ :=
  ⟪embed (slice i z p), embed (slice i z q)⟫_ℂ * PlaneGaussian.gaussian z

theorem continuous_atPoint (i : ι) (p q : Fock ι) : Continuous (atPoint i p q) :=
  ((continuous_slice i p).inner (continuous_slice i q)).mul
    (by unfold PlaneGaussian.gaussian; fun_prop)

theorem at_monomials (i : ι) (s t : ι →₀ ℕ) (a b : ℂ) (z : ℂ) :
    atPoint i (monomial s a) (monomial t b) z =
      ⟪embed (monomial (s.erase i) a),embed (monomial (t.erase i) b)⟫_ℂ *
      PlaneGaussian.mixed (s i) (t i) z := by
  rw [atPoint, slice_monomial, slice_monomial, map_smul, map_smul, inner_smul_left,
    inner_smul_right, map_pow, PlaneGaussian.mixed]
  ring

theorem coordinate (i : ι) (p q : Fock ι) :
    Integrable (atPoint i p q) ∧
    (∫ z, atPoint i p q z) = (pi:ℂ) * ⟪embed p, embed q⟫_ℂ := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    have e : atPoint i (p+r) q = atPoint i p q + atPoint i r q := by
      ext z : 1
      simp only [Pi.add_apply, atPoint, map_add, inner_add_left, add_mul]
    simp only [e, Pi.add_apply]
    rw [integral_add hp.1 hr.1, hp.2, hr.2, map_add, inner_add_left, mul_add]
    exact ⟨hp.1.add hr.1,rfl⟩
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      have e : atPoint i (monomial s a) (q+r) =
          atPoint i (monomial s a) q + atPoint i (monomial s a) r := by
        ext z : 1
        simp only [Pi.add_apply, atPoint, map_add, inner_add_right, add_mul]
      simp only [e, Pi.add_apply]
      rw [integral_add hq.1 hr.1, hq.2, hr.2, map_add, inner_add_right, mul_add]
      exact ⟨hq.1.add hr.1,rfl⟩
    | monomial t b =>
      constructor
      · rw [show atPoint i (monomial s a) (monomial t b) = _ from funext (at_monomials i s t a b)]
        exact (PlaneGaussian.mixed_integrable _ _).const_mul _
      · simp_rw [at_monomials]
        rw [integral_const_mul, PlaneGaussian.integral, against_monomial, against_monomial,
          coeff_monomial, coeff_monomial]
        by_cases h : s = t
        · subst t
          simp only [ite_true, weight_split i s, Complex.ofReal_mul, Complex.ofReal_natCast]
          ring
        · by_cases e : s i = t i
          · have g : s.erase i ≠ t.erase i := by
              intro w
              apply h
              ext j
              by_cases d : j = i
              · subst j; exact e
              · rw [← Finsupp.erase_ne d, w, Finsupp.erase_ne d]
            simp only [ite_eq_right g, ite_eq_right h, mul_zero, zero_mul]
          · simp only [ite_eq_right e, ite_eq_right h, mul_zero]

end
end Theory.FockSlice
