import math.RelativeEntropy

/-!
# Finite spectral calculus in a chosen orthonormal basis

The prescribed diagonalization may have repeated eigenvalues and a kernel.
It need not be the one chosen by the library.
-/
noncomputable section
namespace Theory.PureSpectral
open Matrix StrongSubadditivity
open scoped ComplexOrder Kronecker

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem diagonal_intertwine {p : n → ℝ} {q : m → ℝ} {W : Matrix n m ℂ}
    (h : diagR p * W = W * diagR q) (f : ℝ → ℝ) :
    diagR (f ∘ p) * W = W * diagR (f ∘ q) := by
  ext i j
  have e := congrArg (fun X => X i j) h
  simp only [diagR,diagonal_mul, Matrix.mul_diagonal,Function.comp_apply] at e ⊢
  by_cases hw : W i j = 0
  · simp [hw]
  rw [mul_comm (W i j)] at e
  have he := Complex.ofReal_injective (mul_right_cancel₀ hw e)
  rw [he,mul_comm]

theorem of_spectrum {A U : Matrix n n ℂ} {p : n → ℝ} (hA : A.IsHermitian)
    (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1) (he : A = U * diagR p * Uᴴ)
    (f : ℝ → ℝ) : cfc f A = U * diagR (f ∘ p) * Uᴴ := by
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  let q := hA.eigenvalues
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have e : A = V * diagR q * Vᴴ := hA.spectral_theorem
  have ef : cfc f A = V * diagR (f ∘ q) * Vᴴ := by rw [hA.cfc_eq]; rfl
  have le : Uᴴ * A = diagR p * Uᴴ := by rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu',one_mul]
  have ri : A * V = V * diagR q := by rw [e,Matrix.mul_assoc _ Vᴴ,hv',Matrix.mul_one]
  have w : diagR p * (Uᴴ * V) = Uᴴ * V * diagR q := by
    rw [← Matrix.mul_assoc,← le,Matrix.mul_assoc,ri,Matrix.mul_assoc]
  have z := congrArg (fun X => U * X * Vᴴ) (diagonal_intertwine w f)
  rw [← Matrix.mul_assoc U (diagR _),← Matrix.mul_assoc _ Uᴴ V,
    Matrix.mul_assoc _ V Vᴴ,hv,Matrix.mul_one,
    ← Matrix.mul_assoc U _ (diagR _),← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul] at z
  exact ef.trans z.symm

theorem on_diagonal (p : n → ℝ) (f : ℝ → ℝ) : cfc f (diagR p) = diagR (f ∘ p) := by
  have h : (diagR p).IsHermitian := by
    change (diagR p)ᴴ = diagR p
    simp [diagR]
  simpa using of_spectrum (p := p) (U := 1) h (by simp) (by simp) (by simp) f

theorem conjugate {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (W : unitaryGroup n ℂ) (f : ℝ → ℝ) :
    cfc f (W.val * A * W.valᴴ) = W.val * cfc f A * W.valᴴ := by
  let V : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let p := hA.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hw : W.val * W.valᴴ = 1 := Unitary.coe_mul_star_self W
  have hw' : W.valᴴ * W.val = 1 := Unitary.coe_star_mul_self W
  have e : A = V * diagR p * Vᴴ := hA.isHermitian.spectral_theorem
  have ef : cfc f A = V * diagR (f ∘ p) * Vᴴ := by rw [hA.isHermitian.cfc_eq]; rfl
  rw [of_spectrum (U := W.val * V) (p := p) (hA.mul_mul_conjTranspose_same _).isHermitian
    (by rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc W.val V,hv,Matrix.mul_one,hw])
    (by rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ W.valᴴ,hw',Matrix.mul_one,hv'])
    (by rw [e,conjTranspose_mul]; simp only [Matrix.mul_assoc]) f,ef,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Theory.PureSpectral
