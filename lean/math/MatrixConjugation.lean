import math.MatrixOscillator

/-!
# From conjugation invariance to the infinitesimal identities

Here invariance is tested at every numerical complex matrix under all
changes of basis. Differentiation along exponentials of matrix units
gives the polynomial identities needed for the radial part. Permutation
matrices imply symmetry on the diagonal.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Matrix NormedSpace

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def read (A : Mat n) : Poly (Entry n) →+* ℂ := eval (fun a => A a.1 a.2)

def ClassFunction (f : Poly (Entry n)) : Prop :=
  ∀ A B C : Mat n, B * C = 1 → C * B = 1 → read (C * A * B) f = read A f

theorem read_X (A : Mat n) (i j : Fin n) : read A (X (i,j)) = A i j := by simp [read]

theorem read_C (A : Mat n) (c : ℂ) : read A (MvPolynomial.C c) = c := eval_C c

theorem read_ext {f g : Poly (Entry n)} (h : ∀ A, read A f = read A g) : f = g :=
  MvPolynomial.funext fun v => h (Matrix.of fun i j => v (i,j))

theorem generate_X (i j a b : Fin n) :
    generator i j (X (a,b)) =
      (if b = j then X (a,i) else 0) - (if a = i then X (j,b) else 0) := by
  simp only [generate, pderiv_X, Pi.single_apply, Prod.mk.injEq, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero]
  congr 1
  · simp [ite_and]
  · simp_rw [show ∀ k : Fin n, (a = i ∧ b = k) ↔ (b = k ∧ a = i) from fun _ => and_comm, ite_and]
    simp

section Rates
open scoped Matrix.Norms.Operator

theorem orbit_derivative (A B : Mat n) :
    HasDerivAt (fun t : ℝ => exp (t • (-B)) * A * exp (t • B)) (A * B - B * A) 0 := by
  have h := ((hasDerivAt_exp_smul_const (-B) (0:ℝ)).mul_const A).fun_mul
    (hasDerivAt_exp_smul_const B (0:ℝ))
  simpa [sub_eq_add_neg, add_comm] using! h

theorem read_derivative (i j : Fin n) (A : Mat n) (f : Poly (Entry n)) :
    HasDerivAt (fun t : ℝ => read
      (exp (t • (-single i j 1)) * A * exp (t • single i j 1)) f)
      (read A (generator i j f)) 0 := by
  have variable_rate (a b : Fin n) :
      HasDerivAt (fun t : ℝ => read
        (exp (t • (-single i j 1)) * A * exp (t • single i j 1)) (X (a,b)))
        (read A (generator i j (X (a,b)))) 0 := by
    simp only [read_X]
    have e := ((Matrix.entryLinearMap ℝ ℂ a b : Mat n →ₗ[ℝ] ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 (orbit_derivative A (single i j 1))
    refine e.congr_deriv ?_
    change (A * (single i j 1 : Mat n) - (single i j 1 : Mat n) * A) a b = _
    rw [generate_X, map_sub, Matrix.sub_apply]
    congr 1
    · by_cases h : b = j
      · simp [h, read_X]
      · rw [mul_single_apply_of_ne _ _ _ _ _ h, ite_eq_right h, map_zero]
    · by_cases h : a = i
      · simp [h, read_X]
      · rw [single_mul_apply_of_ne _ _ _ _ _ h, ite_eq_right h, map_zero]
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [read_C, generate, pderiv_C, mul_zero, sub_zero, Finset.sum_const_zero, map_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add]
    exact hf.fun_add hg
  | mul_X f a h =>
    rcases a with ⟨a,b⟩
    simp only [generate_mul, map_add, map_mul]
    simpa only [zero_smul, exp_zero, one_mul, mul_one] using h.fun_mul (variable_rate a b)

/-- No infinitesimal constraints are assumed in the definition of a class function. -/
theorem ClassFunction.invariant {f : Poly (Entry n)} (h : ClassFunction f) : Invariant f := by
  intro i j
  apply read_ext
  intro A
  have e (t : ℝ) : read (exp (t • (-single i j 1)) * A * exp (t • single i j 1)) f =
      read A f := by
    apply h
    · rw [smul_neg]
      simpa using! (NormedSpace.exp_add_of_commute
        (Commute.refl (t • (single i j 1 : Mat n))).neg_right).symm
    · rw [smul_neg]
      simpa using! (NormedSpace.exp_add_of_commute
        (Commute.refl (t • (single i j 1 : Mat n))).neg_left).symm
  have d := read_derivative i j A f
  simp_rw [e] at d
  rw [map_zero]
  exact d.unique (hasDerivAt_const _ _)

end Rates

theorem restrict_eval (f : Poly (Entry n)) (x : Fin n → ℂ) :
    eval x (restrict f) = read (diagonal x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [read_C, restrict]
  | add f g hf hg => simp [hf,hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    rw [map_mul, map_mul, map_mul, h, restrict_X, read_X]
    simp [diagonal_apply, apply_ite (eval x)]

theorem ClassFunction.symmetric {f : Poly (Entry n)} (h : ClassFunction f) :
    (restrict f).IsSymmetric := by
  intro σ
  apply MvPolynomial.funext
  intro x
  let I := (1 : Mat n)
  have e := h (diagonal x) (I.submatrix id σ) (I.submatrix σ id)
    (by rw [submatrix_mul_equiv, show I * I = I by exact one_mul _, submatrix_id_id])
    (by rw [← submatrix_mul _ _ _ id _ Function.bijective_id]; simp [I])
  rw [eval_rename, restrict_eval, restrict_eval]
  have eq : I.submatrix σ id * diagonal x * I.submatrix id σ = diagonal (x ∘ σ) := by
    conv_lhs => arg 1; arg 2; rw [← submatrix_id_id (diagonal x)]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id,
      ← submatrix_mul _ _ _ id _ Function.bijective_id]
    simp [I]
  rwa [eq] at e

end
end Theory.MatrixOscillator
