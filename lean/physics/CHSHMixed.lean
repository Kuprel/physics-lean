import math.CHSHMixed
import physics.CHSHOperators

/-!
# Finite CHSH tests with an arbitrary density matrix
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

open Matrix Composite
open Universal (ketbra)
open scoped Kronecker MatrixOrder ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "K" => EuclideanSpace ℂ (ι × ι)

variable {P Q R S : Matrix ι ι ℂ}

theorem mixed {ρ : M} {δ : ℝ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : IsCHSHTuple P Q R S)
    (hq : 2*√2 - (ρ * (P*R + P*S + Q*R - Q*S)).trace.re ≤ δ) :
    ∃ ψ : ι × ι → ℂ, ptraceB (ketbra ψ ψ) = ρ ∧ ‖(WithLp.toLp 2 ψ : K)‖ = 1 ∧
      ∃ u, Certified (alice (liftTuple h)) (bob (liftTuple h)) (WithLp.toLp 2 ψ) u (bound δ) := by
  obtain ⟨ψ,hψ,e⟩ := Entanglement.purification hρ ht
  have hv : ‖(WithLp.toLp 2 ψ : K)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change (star ψ ⬝ᵥ ψ).re = 1^2
    simp [hψ]
  refine ⟨ψ,e,hv,certify (liftTuple h) hv ?_⟩
  rw [← map_mul,← map_mul,← map_mul,← map_mul,← map_add,← map_add,← map_sub,
    pure_expectation,e]
  exact hq

/-- The same tensor convention and trace score as in `Locc.tsirelson_state`. -/
theorem mixed_pair {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} {δ : ℝ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (sa : A₀.IsHermitian) (sx : A₁.IsHermitian) (sb : B₀.IsHermitian) (sy : B₁.IsHermitian)
    (aa : A₀*A₀ = 1) (xx : A₁*A₁ = 1) (bb : B₀*B₀ = 1) (yy : B₁*B₁ = 1)
    (hq : 2*√2 - (ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace.re ≤ δ) :
    let h := liftTuple (Locc.isCHSHTuple_kronecker A₀ A₁ B₀ B₁ sa sx sb sy aa xx bb yy)
    ∃ ψ : (m × n) × (m × n) → ℂ, ptraceB (ketbra ψ ψ) = ρ ∧
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ _)‖ = 1 ∧
        ∃ u, Certified (alice h) (bob h) (WithLp.toLp 2 ψ) u (bound δ) := by
  apply mixed hρ ht (Locc.isCHSHTuple_kronecker A₀ A₁ B₀ B₁ sa sx sb sy aa xx bb yy)
  simpa only [Locc.lift_mul_lift] using hq

end
end Theory.Rigidity
