import math.CPTCharge
import physics.CPTMass

/-! # CPT reverses additive internal charges -/
namespace Theory.CPT
open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {A H : Type*} {F : Fields A} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Wightman
variable (W : Wightman F H) {U : ℝ → H ≃ₗᵢ[ℂ] H} {q : A → ℝ}

theorem commutes (h : Internal W U q) (t : ℝ) (x : H) :
    W.theta (U t x) = U t (W.theta x) := by
  refine W.extend _ _ ?_ x
  intro w
  by_cases hw : W.ket w = 0
  · have hz : W.theta 0 = 0 := norm_eq_zero.mp (by rw [W.theta.norm,norm_zero])
    rw [hw,map_zero,hz,map_zero]
  rw [h,W.theta.smul,W.on_words,image,map_smul,h,W.dual_charge h w hw,smul_comm]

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
