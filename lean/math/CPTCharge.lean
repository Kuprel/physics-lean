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

theorem commutes (h : Internal W U q) (t : ℝ) (x : H) :
    W.theta (U t x) = U t (W.theta x) := by
  refine W.extend _ _ ?_ x
  intro w
  by_cases hw : W.ket w = 0
  · have hz : W.theta 0 = 0 := norm_eq_zero.mp (by rw [W.theta.norm,norm_zero])
    rw [hw,map_zero,hz,map_zero]
  rw [h,W.theta.smul,W.on_words,image,map_smul,h,W.dual_charge h w hw,smul_comm]

/-- The strong infinitesimal charge eigenvalue in U(t) = exp(i t Q). -/
def Charged (U : ℝ → H ≃ₗᵢ[ℂ] H) (x : H) (p : ℝ) :=
  HasDerivAt (fun t => U t x) ((I*(p:ℂ)) • x) 0

theorem charge (h : Internal W U q) {x : H} {p : ℝ} (hp : Charged U x p) :
    Charged U (W.theta x) (-p) := by
  let L : H →L[ℝ] H :=
    { toFun := W.theta.act
      map_add' := W.theta.add
      map_smul' := by
        intro c y
        simpa [Complex.coe_smul] using W.theta.smul (c:ℂ) y
      cont := W.theta.isometry.continuous }
  have d := L.hasFDerivAt.comp_hasDerivAt 0 hp
  change HasDerivAt (fun t => W.theta (U t x)) (W.theta ((I*(p:ℂ)) • x)) 0 at d
  simp only [W.commutes h,W.theta.smul,map_mul,conj_I,conj_ofReal,neg_mul] at d
  simpa only [Charged,ofReal_neg,mul_neg] using d

theorem opposite (h : Internal W U q) {x : H} (hx : x ≠ 0) {p a : ℝ}
    (hp : Charged U x p) (ha : Charged U (W.theta x) a) : a = -p := by
  have hne : W.theta x ≠ 0 := norm_ne_zero_iff.mp
    (by rw [W.theta.norm]; exact norm_ne_zero_iff.mpr hx)
  have e := ha.unique (W.charge h hp)
  exact Complex.ofReal_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ hne e))

end Wightman
end
end Theory.CPT
