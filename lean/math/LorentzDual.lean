import Mathlib
import math.Irreducible

/-!
# Oriented dual of a momentum and a test vector

In signature (+,−,−,−) we fix the sign by pairing the infinitesimal
matrix with a second vector and taking the determinant in the order
momentum, test, input, output test.
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

open Matrix
abbrev Four := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def sign : Four := ![1,-1,-1,-1]
def metric : Mat := Matrix.diagonal sign
def pair (v w : Four) := v ⬝ᵥ (metric *ᵥ w)

theorem pair_eq (v w : Four) :
    pair v w = v 0*w 0 - v 1*w 1 - v 2*w 2 - v 3*w 3 := by
  simp [pair,metric,sign,dotProduct,Fin.sum_univ_four,mulVec_diagonal]
  ring

def e (i : Fin 4) : Four := Pi.single i 1

theorem pair_e (v : Four) (i : Fin 4) : pair v (e i) = sign i * v i := by
  fin_cases i <;> simp [pair_eq,e,sign]

theorem separate {v w : Four} (h : ∀ x, pair v x = pair w x) : v = w := by
  funext i
  have he := h (e i)
  rw [pair_e,pair_e] at he
  exact mul_left_cancel₀ (by fin_cases i <;> simp [sign] : sign i ≠ 0) he

/-- An infinitesimal Lorentz matrix with angular coordinates r and
boost coordinates b. Boosts have negative time-space entries. -/
def lie (x y z u v w : ℝ) : Mat :=
  !![0,-u,-v,-w; -u,0,-z,y; -v,z,0,-x; -w,-y,x,0]

/-- The generator dual to the momentum and a test vector. -/
def dual (p t : Four) : Mat :=
  lie (p 1*t 0-p 0*t 1) (p 2*t 0-p 0*t 2) (p 3*t 0-p 0*t 3)
    (p 2*t 3-p 3*t 2) (p 3*t 1-p 1*t 3) (p 1*t 2-p 2*t 1)

def vol (p t v w : Four) : ℝ := Matrix.det (Matrix.of ![p,t,v,w])

set_option maxHeartbeats 600000 in
theorem volume_identity (p t v w : Four) :
    pair (dual p t *ᵥ v) w = vol p t v w := by
  rw [pair_eq,vol,det_succ_row_zero]
  simp [dual,lie,mulVec,dotProduct,Fin.sum_univ_four,det_fin_three,Matrix.submatrix_apply,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

theorem fixes (p t : Four) : dual p t *ᵥ p = 0 := by
  funext i
  fin_cases i <;> simp [dual,lie,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem skew (p t v w : Four) : pair (dual p t *ᵥ v) w + pair v (dual p t *ᵥ w) = 0 := by
  simp [pair_eq,dual,lie,dotProduct,Fin.sum_univ_four]
  ring

/-- Only proper frames preserve the orientation used in the dual. -/
structure Frame (L : Mat) : Prop where
  metric_eq : Lᵀ * metric * L = metric
  proper : L.det = 1

namespace Frame
variable {L : Mat} (h : Frame L)
include h

theorem unit : IsUnit L.det := by rw [h.proper]; exact isUnit_one

theorem onto (x : Four) : L *ᵥ (L⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ h.unit,one_mulVec]

theorem isometry (v w : Four) : pair (L *ᵥ v) (L *ᵥ w) = pair v w := by
  rw [pair,pair,← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,h.metric_eq]

theorem oriented (p t v w : Four) :
    vol (L *ᵥ p) (L *ᵥ t) (L *ᵥ v) (L *ᵥ w) = vol p t v w := by
  let A : Mat := Matrix.of ![p,t,v,w]
  have he : Matrix.of ![L *ᵥ p,L *ᵥ t,L *ᵥ v,L *ᵥ w] = A * Lᵀ := by
    ext i j
    fin_cases i <;> simp [A,Matrix.mul_apply,mulVec,dotProduct,mul_comm]
  rw [vol,he,det_mul,det_transpose,h.proper,mul_one]
  rfl

theorem covariance (p t : Four) :
    dual (L *ᵥ p) (L *ᵥ t) * L = L * dual p t := by
  apply Matrix.mulVec_injective
  funext v
  apply separate
  intro w
  obtain ⟨w,rfl⟩ := (show ∃ u, w = L *ᵥ u from ⟨_,(h.onto w).symm⟩)
  rw [← mulVec_mulVec,← mulVec_mulVec,h.isometry,volume_identity,volume_identity,h.oriented]

theorem conjugate (p t : Four) :
    L⁻¹ * dual (L *ᵥ p) (L *ᵥ t) * L = dual p t := by
  rw [Matrix.mul_assoc,h.covariance,nonsing_inv_mul_cancel_left _ _ h.unit]

end Frame

end
end Theory.PauliLubanski
