import math.ImaginaryAverages

/-!
# Uniqueness of the unitary group with given analytic generator

The bounded transform C parametrizes the endpoint pairs (Cx,x−Cx).
Each positive weighted sum of the two endpoints ranges over the
entire Hilbert space. Two successive midpoint pairings therefore
determine all real-time matrix elements.
-/
namespace Theory.ImaginaryTime
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open ModularStrip Stone StripIntegral
open scoped ComplexConjugate InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U V : Flow H} {C : H →L[ℂ] H} {x : H}

def Implements (U : Flow H) (C : H →L[ℂ] H) : Prop :=
  ∀ x, Imaginary U (C x) (x-C x)

theorem onto (p : Implements U C) (θ : ℝ) :
    Function.Surjective (fun x => combine θ (C x) (x-C x)) := by
  let k := scale θ
  have hk : 0 < k := scale_pos θ
  let c : ℝ≥0 := ⟨min k k⁻¹,(lt_min hk (inv_pos.mpr hk)).le⟩
  have hc : 0 < c := lt_min hk (inv_pos.mpr hk)
  let A : H →L[ℂ] H := (k:ℂ) • (1-C) + (k:ℂ)⁻¹ • C
  have e : IsUnit A := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A hc
    intro u
    have h := positive (p u)
    have l : 0 ≤ (⟪C u,u⟫_ℂ).re := by
      rw [inner_sub_right,sub_re] at h
      exact (inner_self_nonneg (𝕜:=ℂ) (x:=C u)).trans (sub_nonneg.mp h)
    have r : 0 ≤ (⟪u-C u,u⟫_ℂ).re := by
      have j : 0 ≤ (⟪u-C u,u-C u⟫_ℂ).re := inner_self_nonneg (𝕜:=ℂ) (x:=u-C u)
      rw [inner_sub_right,sub_re,← inner_conj_symm (u-C u) (C u),conj_re] at j
      linarith
    have t : (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) u
    have a := mul_le_mul_of_nonneg_right (min_le_left k k⁻¹) r
    have b := mul_le_mul_of_nonneg_right (min_le_right k k⁻¹) l
    apply le_trans _ (Complex.re_le_norm _)
    simp only [A,add_apply,smul_apply,sub_apply,one_apply_eq_self,inner_add_left,
      inner_smul_left,conj_ofReal,add_re,← ofReal_inv,re_ofReal_mul]
    change ‖u‖^2 * min k k⁻¹ ≤ _
    have g : (⟪u-C u,u⟫_ℂ).re + (⟪C u,u⟫_ℂ).re = ‖u‖^2 := by
      rw [← add_re,← inner_add_left,sub_add_cancel,t]
    rw [← g,add_mul]
    linarith only [a,b]
  intro y
  refine ⟨(↑(e.unit⁻¹) : H →L[ℂ] H) y,?_⟩
  exact DFunLike.congr_fun e.unit.val_inv y

omit [CompleteSpace H] in
def backward (U : Flow H) : Flow H where
  U t := U.U (-t)
  zero x := by rw [neg_zero,U.zero]
  add t s x := by rw [neg_add,U.add]
  strong x := (U.strong x).comp continuous_id'.neg
omit [CompleteSpace H] in
theorem reverse {y : H} (h : Imaginary U x y) : Imaginary (backward U) y x := by
  intro a
  obtain ⟨F,r,l,d⟩ := h a
  have m : MapsTo (fun z : ℂ => 1-z) inside inside := by
    intro z hz
    change (1-z).re ∈ Ioo (0:ℝ) 1
    change z.re ∈ Ioo (0:ℝ) 1 at hz
    simp only [sub_re,one_re,mem_Ioo]
    constructor <;> linarith [hz.1,hz.2]
  have n : MapsTo (fun z : ℂ => 1-z) strip strip := by
    intro z hz
    change (1-z).re ∈ Icc (0:ℝ) 1
    change z.re ∈ Icc (0:ℝ) 1 at hz
    simp only [sub_re,one_re,mem_Icc]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨_,StripTransforms.pre r _ (by fun_prop) m n,fun t => ?_,fun t => ?_⟩
  · change F (1-edge t) = _
    rw [show 1-edge t = 1+edge (-t) by simp [edge,sub_eq_add_neg],d]
    rfl
  change F (1-(1+edge t)) = _
  rw [show 1-(1+edge t) = edge (-t) by simp [edge],l]
  rfl
omit [CompleteSpace H] in
theorem Implements.backward (h : Implements U C) : Implements (backward U) (1-C) := by
  intro x
  rw [sub_apply,one_apply_eq_self,sub_sub_cancel]
  exact reverse (h x)

end
end Theory.ImaginaryTime
