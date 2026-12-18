import math.PetzRoots
import math.ResolventSpan
import math.PureSpectral

/-!
# Spectral ratios for a pair of positive matrices

In two different eigenbases the left and right multiplication operators
are simultaneously diagonal. The resolvent test is defined by a real
function on finitely many ratios. A zero denominator is dealt with by
the support inclusion.
-/
namespace Theory.Petz
open Matrix RelativeEntropy StrongSubadditivity
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

structure Diag (T : Matrix n n ℂ) where
  U : Matrix n n ℂ
  p : n → ℝ
  nn : ∀ i, 0 ≤ p i
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  eq : T = U * diagR p * Uᴴ

def diagonalize (h : ρ.PosSemidef) : Diag ρ where
  U := h.isHermitian.eigenvectorUnitary
  p := h.isHermitian.eigenvalues
  nn := h.eigenvalues_nonneg
  left := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  right := Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  eq := h.isHermitian.spectral_theorem

namespace Diag
variable (P : Diag ρ) (Q : Diag σ)

def ratios := Finset.univ.image (fun ij : n × n => P.p ij.1 / Q.p ij.2)

theorem ratio_mem (i j : n) : P.p i / Q.p j ∈ P.ratios Q :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

theorem ratios_nn (x : ℝ) (h : x ∈ P.ratios Q) : 0 ≤ x := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact div_nonneg (P.nn i) (Q.nn j)

def cells (f : ℝ → ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => (f (P.p i / Q.p j) : ℂ) * (P.Uᴴ * Q.U) i j

def eval : (ℝ → ℝ) →ₗ[ℝ] Matrix n n ℂ where
  toFun f := P.U * P.cells Q f * Q.Uᴴ
  map_add' f g := by
    have e : P.cells Q (f + g) = P.cells Q f + P.cells Q g := by
      ext i j
      simp [cells,add_mul]
    rw [e,Matrix.mul_add,Matrix.add_mul]
  map_smul' r f := by
    have e : P.cells Q (r • f) = r • P.cells Q f := by
      ext i j
      simp [cells,Complex.real_smul,mul_assoc]
    rw [RingHom.id_apply,e,Matrix.mul_smul,Matrix.smul_mul]

open scoped Matrix.Norms.Elementwise in
theorem depends : ResolventSpan.Depends (P.ratios Q) (P.eval Q) := by
  intro f g he
  have e : P.cells Q f = P.cells Q g := by
    ext i j
    rw [cells,cells,of_apply,of_apply,he _ (P.ratio_mem Q i j)]
  change P.U * P.cells Q f * Q.Uᴴ = P.U * P.cells Q g * Q.Uᴴ
  rw [e]

theorem eval_sqrt (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    P.eval Q Real.sqrt = root ρ * inverseRoot σ := by
  have e : P.cells Q Real.sqrt =
      diagR (Real.sqrt ∘ P.p) * (P.Uᴴ * Q.U) * diagR (fun j => (Real.sqrt (Q.p j))⁻¹) := by
    ext i j
    simp only [cells,of_apply,diagR,mul_diagonal,diagonal_mul,Function.comp_apply,
      Real.sqrt_div (P.nn i),Complex.ofReal_div,Complex.ofReal_inv]
    rw [div_eq_mul_inv]
    ring
  change P.U * P.cells Q Real.sqrt * Q.Uᴴ = _
  rw [e,root,inverseRoot,PureSpectral.of_spectrum hp.isHermitian P.right P.left P.eq,
    PureSpectral.of_spectrum hq.isHermitian Q.right Q.left Q.eq]
  simp only [Function.comp_def,Matrix.mul_assoc]

theorem left_mul : P.Uᴴ * ρ = diagR P.p * P.Uᴴ := by
  conv_lhs => rhs; rw [P.eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.left,Matrix.one_mul]

theorem right_mul : ρ * P.U = P.U * diagR P.p := by
  conv_lhs => lhs; rw [P.eq]
  rw [Matrix.mul_assoc _ P.Uᴴ,P.left,Matrix.mul_one]

theorem reconstruct (M : Matrix n n ℂ) :
    P.U * (P.Uᴴ * M * Q.U) * Q.Uᴴ = M := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.right,Matrix.one_mul,
    Matrix.mul_assoc,Q.right,Matrix.mul_one]

theorem null_column (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    (i j : n) (h : Q.p j = 0) : (P.p i : ℂ) * (P.Uᴴ * Q.U) i j = 0 := by
  let Y := ρ * inverseRoot σ * inverseRoot σ
  have e : Y * σ = ρ := by
    rw [show Y = ρ * inverseRoot σ * inverseRoot σ from rfl,Matrix.mul_assoc _ _ σ,inv_mul hq,
      Matrix.mul_assoc,inv_root,support_mul hp hq hs]
  have k : diagR P.p * (P.Uᴴ * Q.U) = (P.Uᴴ * Y * Q.U) * diagR Q.p := by
    rw [← Matrix.mul_assoc,← P.left_mul,Matrix.mul_assoc _ Q.U,← Q.right_mul,
      Matrix.mul_assoc P.Uᴴ Y,← Matrix.mul_assoc Y,e,Matrix.mul_assoc]
  have u := congrArg (fun M => M i j) k
  simpa only [diagR,diagonal_mul,mul_diagonal,h,Complex.ofReal_zero,mul_zero] using u

private theorem scalar {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) (h : y = 0 → (x : ℂ) * z = 0) :
    (1-t) • ((x : ℂ) * (↑(ResolventSpan.kernel t (x/y)) * z)) +
    t • (↑(ResolventSpan.kernel t (x/y)) * z * (y : ℂ)) = (x : ℂ) * z := by
  by_cases e : y = 0
  · simp [ResolventSpan.kernel,e,h e]
  have d : 0 < (1-t)*(x/y)+t :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (div_nonneg hx hy)) ht.1
  have r : (1-t) * x * ResolventSpan.kernel t (x/y) +
      t * ResolventSpan.kernel t (x/y) * y = x := by
    calc
      _ = ((1-t)*(x/y)+t) * ResolventSpan.kernel t (x/y) * y := by
        rw [add_mul,add_mul,mul_right_comm ((1-t)*(x/y)),mul_assoc (1-t) (x/y) y,
          div_mul_cancel₀ _ e]
      _ = x := by rw [ResolventSpan.kernel,mul_div_cancel₀ _ d.ne',div_mul_cancel₀ _ e]
  have a := congrArg Complex.ofReal r
  push_cast at a
  rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination z * a

/-- The normal equation for the relative-entropy variational problem. -/
theorem solves (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let Y := P.eval Q (ResolventSpan.kernel t)
    (1-t) • (ρ * Y) + t • (Y * σ) = ρ := by
  intro Y
  have e : P.Uᴴ * Y * Q.U = P.cells Q (ResolventSpan.kernel t) := by
    change P.Uᴴ * (P.U * P.cells Q _ * Q.Uᴴ) * Q.U = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.left,Matrix.one_mul,
      Matrix.mul_assoc,Q.left,Matrix.mul_one]
  suffices h : P.Uᴴ * ((1-t) • (ρ * Y) + t • (Y * σ)) * Q.U =
      P.Uᴴ * ρ * Q.U by
    simpa only [P.reconstruct Q] using congrArg (fun M => P.U * M * Q.Uᴴ) h
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc P.Uᴴ ρ,P.left_mul,
    Matrix.mul_assoc (diagR _),Matrix.mul_assoc (diagR _),e,Matrix.mul_assoc P.Uᴴ (Y * σ),
    Matrix.mul_assoc Y,Q.right_mul,← Matrix.mul_assoc Y,← Matrix.mul_assoc P.Uᴴ,
    ← Matrix.mul_assoc P.Uᴴ,e,Matrix.mul_assoc (diagR _)]
  ext i j
  simp only [diagR,diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.smul_apply,cells,of_apply]
  exact scalar (P.nn i) (Q.nn j) ht _ (P.null_column Q hp hq hs i j)

end Diag
end
end Theory.Petz
