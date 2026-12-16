import FromAxioms.InvariantChannels

/-!
# Unitarity and the optical theorem

Use packets so that momentum-conserving delta distributions are never
squared. The transition operator is defined by S = 1 + iT. We also
give the interference identity between different incident packets.
-/
namespace FromAxioms.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : H ≃ₗᵢ[ℂ] H)

def transition (x : H) := -I • (S x - x)

theorem decompose (x : H) : S x = x + I • transition S x := by
  rw [transition,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,add_sub_cancel]

theorem unitary_cut (x y : H) :
    ⟪transition S x,transition S y⟫_ℂ =
      -I * (⟪x,transition S y⟫_ℂ - ⟪transition S x,y⟫_ℂ) := by
  have h := S.inner_map_map x y
  rw [decompose S x,decompose S y,inner_add_left,inner_add_right,inner_add_right,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,conj_I,
    ← mul_assoc,neg_mul I I,I_mul_I,neg_neg,one_mul] at h
  linear_combination h

theorem forward (x : H) : ‖transition S x‖^2 = 2 * (⟪x,transition S x⟫_ℂ).im := by
  have h := unitary_cut S x x
  rw [inner_self_eq_norm_sq_to_K,← inner_conj_symm (𝕜 := ℂ) (transition S x) x] at h
  have he := congrArg Complex.re h
  change ((‖transition S x‖ : ℂ)^2).re = _ at he
  rw [← Complex.ofReal_pow,ofReal_re] at he
  rw [he]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im,
    Complex.sub_im,Complex.conj_im]
  ring

variable {ι : Type*} {C : ι → Channel} (U : States C ≃ₗᵢ[ℂ] States C)

theorem interference (x y : States C) :
    HasSum (fun i => ∫ p, conj ((transition U x i) p) * ((transition U y i) p) ∂(C i).μ)
      (-I * (⟪x,transition U y⟫_ℂ - ⟪transition U x,y⟫_ℂ)) := by
  rw [← unitary_cut]
  exact channel_overlap _ _

theorem optical_theorem (x : States C) :
    HasSum (fun i => ∫ p, ‖(transition U x i) p‖^2 ∂(C i).μ)
      (2 * (⟪x,transition U x⟫_ℂ).im) := by
  rw [← forward]
  exact channel_norm _


end
end FromAxioms.Optical
