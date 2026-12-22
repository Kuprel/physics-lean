import math.CPTMass

/-! # CPT reverses additive internal charges -/
namespace Theory.CPT
open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

def character (q t : ℝ) := exp (q * (t:ℂ) * I)
def internal (q : A → ℝ) (t : ℝ) := product (fun p : Letter A => character (q p.1) t)

theorem unit_internal (q : A → ℝ) (t : ℝ) (w : Word A) :
    conj (internal q t w) * internal q t w = 1 := by
  unfold internal
  induction w with
  | nil => simp
  | cons p w h =>
    rw [product_cons,map_mul,mul_mul_mul_comm,h,mul_one,character,← exp_conj,← exp_add]
    simp

theorem adjoint_phase (q : A → ℝ) (t : ℝ) (F : Fields A) (w : Word A) :
    internal q t (F.dagger w) = internal q t (F.mirror w) := by
  simp [internal,Fields.dagger,Fields.mirror,product,Function.comp_def,Fields.adj,reflect]

/-- Diagonalize a single internal one-parameter group in the multiplet.
The charges of adjoint components are not prescribed. -/
def Internal (W : Wightman F H) (U : ℝ → H ≃ₗᵢ[ℂ] H) (q : A → ℝ) : Prop :=
  ∀ t w, U t (W.ket w) = internal q t w • W.ket w

namespace Wightman
variable (W : Wightman F H) {U : ℝ → H ≃ₗᵢ[ℂ] H} {q : A → ℝ}
omit [CompleteSpace H] in
theorem dual_charge (h : Internal W U q) (w : Word A) (hw : W.ket w ≠ 0) (t : ℝ) :
    internal q t (F.mirror w) = conj (internal q t w) := by
  let d := F.dagger w ++ w
  have hz : ⟪W.ket [],W.ket d⟫_ℂ ≠ 0 := by
    have k : ⟪W.ket [],W.ket d⟫_ℂ = ⟪W.ket w,W.ket w⟫_ℂ := by
      rw [W.gram,W.gram]; rfl
    rw [k]
    exact inner_self_ne_zero.mpr hw
  have e := (U t).inner_map_map (W.ket []) (W.ket d)
  rw [h,h,show internal q t [] = 1 by rfl,one_smul,inner_smul_right] at e
  have hh : internal q t d = 1 := mul_right_cancel₀ hz (e.trans (one_mul _).symm)
  have hd : internal q t d = internal q t (F.dagger w) * internal q t w :=
    product_append _ _ _
  rw [hd,adjoint_phase] at hh
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (unit_internal q t w))
    (hh.trans (unit_internal q t w).symm)

/-- The strong infinitesimal charge eigenvalue in U(t) = exp(i t Q). -/
def Charged (U : ℝ → H ≃ₗᵢ[ℂ] H) (x : H) (p : ℝ) :=
  HasDerivAt (fun t => U t x) ((I*(p:ℂ)) • x) 0

end Wightman
end
end Theory.CPT
