import FromAxioms.ResolventClip

/-!
# Clipping does not increase the distance from a complementary vector

The left and right norm losses pay for the mixed term because the
source commutes with the clipping operators.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

namespace Clip

variable {L : ℝ} (p : Clip M B L)

theorem bd (hl : 0 < L) : ‖B * p.D‖ ≤ L := by
  have h : star (B * p.D) * (B * p.D) ≤ (L^2) • (1 : H →L[ℂ] H) := by
    rw [star_mul,p.sd.star_eq,mul_assoc,← mul_assoc (star B),← mul_assoc]
    exact p.bound
  apply ContinuousLinearMap.opNorm_le_bound _ hl.le
  intro x
  have e := le_form h x
  rw [square_form,smul_apply,one_apply_eq_self,← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul] at e
  have k : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  rw [k,← mul_pow] at e
  exact le_of_sq_le_sq e (by positivity)

theorem left (x : H) :
    ‖(B * p.D) x‖^2 + L^2*‖p.R x‖^2 ≤ ‖B x‖^2 := by
  have h : star (B * p.D) * (B * p.D) + (L^2) • (star p.R * p.R) ≤ star B * B := by
    rw [star_mul,p.sd.star_eq,p.sr.star_eq,mul_assoc,← mul_assoc (star B),← mul_assoc]
    exact p.two
  have e := le_form h x
  rw [add_apply,inner_add_left,Complex.add_re,smul_apply,← Complex.coe_smul,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,square_form,square_form,
    square_form] at e
  exact e

theorem right (x : H) :
    ‖star (B * p.D) x‖^2 + ‖p.R (star B x)‖^2 ≤ ‖star B x‖^2 := by
  have h : star p.D * p.D + star p.R * p.R ≤ 1 := by
    rw [p.sd.star_eq,p.sr.star_eq];exact p.one
  have e := le_form h (star B x)
  rw [add_apply,inner_add_left,Complex.add_re,square_form,square_form,one_apply_eq_self] at e
  have k : (⟪star B x,star B x⟫_ℂ).re = ‖star B x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [star_mul,p.sd.star_eq,mul_apply_eq_comp,← k]
  exact e

theorem cross (hy : Y ∈ M.commutant) (hb : B ∈ M) (c b : H) :
    ⟪B c,Y b⟫_ℂ - ⟪(B * p.D) c,Y b⟫_ℂ =
    ⟪p.R c,Y (p.R (star B b))⟫_ℂ := by
  have k : B c - (B * p.D) c = B (p.R (p.R c)) := by
    rw [← mul_apply_eq_comp p.R,p.rest,sub_apply,one_apply_eq_self,map_sub,mul_apply_eq_comp]
  have e : star B * Y = Y * star B :=
    VonNeumannAlgebra.mem_commutant_iff.mp hy _ (star_mem hb)
  have r : p.R * Y = Y * p.R := VonNeumannAlgebra.mem_commutant_iff.mp hy _ p.r
  rw [← inner_sub_left,k,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp (star B) Y,e,mul_apply_eq_comp Y,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    p.sr.star_eq,← mul_apply_eq_comp p.R Y,r,mul_apply_eq_comp Y]

theorem loss (hy : Y ∈ M.commutant) (hb : B ∈ M) (hl : ‖Y‖ ≤ L) (c b : H) :
    ‖Y b - (B*p.D) c‖^2 + ‖star (B*p.D) b‖^2 ≤ ‖Y b - B c‖^2 + ‖star B b‖^2 := by
  have d : (⟪B c,Y b⟫_ℂ).re - (⟪(B*p.D) c,Y b⟫_ℂ).re ≤
      ‖p.R c‖ * (L * ‖p.R (star B b)‖) := by
    rw [← Complex.sub_re,p.cross hy hb]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((Y.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (norm_nonneg _)))
  rw [norm_sub_rev,norm_sub_rev (Y b),norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  simp only [RCLike.re_to_complex]
  have f := p.left c
  rw [← mul_pow] at f
  nlinarith only [d,f,p.right b,sq_nonneg (L * ‖p.R c‖ - ‖p.R (star B b)‖)]

end Clip

theorem improve (hy : Y ∈ M.commutant) (c b : H) (hb : B ∈ M) :
    ∃ A ∈ M, ‖A‖ ≤ 1 + ‖Y‖ ∧
      ‖Y b - A c‖^2 + ‖star A b‖^2 ≤ ‖Y b - B c‖^2 + ‖star B b‖^2 := by
  have hl : 0 < 1 + ‖Y‖ := by positivity
  obtain ⟨p⟩ := exists_clip hb hl
  exact ⟨B*p.D,mul_mem hb p.d,p.bd hl,p.loss hy hb (by linarith) c b⟩

end
end FromAxioms.RelativeGraph.Resolvent
