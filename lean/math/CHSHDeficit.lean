import Mathlib
import math.Irreducible

/-!
# The CHSH deficit is a sum of two squared residuals
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

theorem root2 : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)

structure Side (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Z : H →ₗᵢ[ℂ] H
  X : H →ₗᵢ[ℂ] H
  zz : ∀ u, Z (Z u) = u
  xx : ∀ u, X (X u) = u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Separated (A B : Side H) : Prop where
  zz : ∀ v, A.Z (B.Z v) = B.Z (A.Z v)
  zx : ∀ v, A.Z (B.X v) = B.X (A.Z v)
  xz : ∀ v, A.X (B.Z v) = B.Z (A.X v)
  xx : ∀ v, A.X (B.X v) = B.X (A.X v)

variable {A B : Side H} {v : H}

theorem Separated.symm (h : Separated A B) : Separated B A :=
  ⟨fun v => (h.zz v).symm,fun v => (h.xz v).symm,
    fun v => (h.zx v).symm,fun v => (h.xx v).symm⟩

def score (A B : Side H) (v : H) : ℝ :=
  (⟪A.Z v,B.Z v⟫_ℂ).re + (⟪A.Z v,B.X v⟫_ℂ).re +
  (⟪A.X v,B.Z v⟫_ℂ).re - (⟪A.X v,B.X v⟫_ℂ).re

theorem score_swap (A B : Side H) (v : H) : score B A v = score A B v := by
  have h (x y : H) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) x y
  unfold score
  rw [h (B.Z v) (A.Z v),h (B.Z v) (A.X v),h (B.X v) (A.Z v),h (B.X v) (A.X v)]
  ring

def error (δ : ℝ) := √(√2 * δ)

end
end Theory.Rigidity
