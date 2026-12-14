import Mathlib

open Complex

variable {R : Type*} [Ring R] [Algebra ℂ R]

example (Q₁ P₁ Q₂ P₂ : R) (a₁ b₁ a₂ b₂ : ℂ) :
    (a₁ • Q₁ + b₁ • P₁) * (a₂ • Q₂ + b₂ • P₂) - (a₂ • Q₂ + b₂ • P₂) * (a₁ • Q₁ + b₁ • P₁)
      = (a₁ * a₂) • (Q₁ * Q₂ - Q₂ * Q₁) + (a₁ * b₂) • (Q₁ * P₂ - P₂ * Q₁)
        - (b₁ * a₂) • (Q₂ * P₁ - P₁ * Q₂) + (b₁ * b₂) • (P₁ * P₂ - P₂ * P₁) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

example (Q P : R) (h : Q * P - P * Q = I • (1 : R)) : P * P * Q - Q * P * P = (-2 * I) • P := by
  have h1 : Q * P = P * Q + I • 1 := eq_add_of_sub_eq' (by rw [h]; abel)
  have : P * P * Q - Q * P * P = P * (P * Q - Q * P) + (P * Q - Q * P) * P := by noncomm_ring
  rw [this, h1]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  module

#check @MvPolynomial.X_mul_pderiv_monomial
#check @MvPolynomial.pderiv_monomial
#check @MvPolynomial.pderiv_X
#check @CliffordAlgebra.contractLeft_ι_mul
#check @CliffordAlgebra.contractLeft_comm
#check @ExteriorAlgebra.ι_add_mul_swap
#check @CliffordAlgebra.contractLeft_one
#check @List.Perm.prod_eq'
#check @Matrix.IsHermitian.spectral_theorem
#check @Matrix.PosDef.eigenvalues_pos
#check @MvPolynomial.induction_on'
#check @Real.sinc
#check @hasDerivAt_iff_tendsto_slope
