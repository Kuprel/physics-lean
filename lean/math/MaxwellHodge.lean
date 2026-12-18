import math.MaxwellPrincipal

/-!
# The two spatial Hodge identities for the flux densities
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

def areaMatrix (b : Space) : Mat := of (fun i j => (unit i ⨯₃ b) j)

theorem area_apply (b : Space) (i j) : areaMatrix b i j = (unit i ⨯₃ b) j := rfl

theorem area_cross (b x : Space) : areaMatrix b *ᵥ x = b ⨯₃ x := by
  ext i
  change (unit i ⨯₃ b) ⬝ᵥ x = _
  rw [dotProduct_comm,triple_product_permutation,unit,single_dotProduct,one_mul]

theorem area_scale (b : Space) (z : ℝ) : areaMatrix (z • b) = z • areaMatrix b := by
  ext i j
  rw [area_apply,map_smul]
  rfl

theorem area_skew (b : Space) : (areaMatrix b)ᵀ = -areaMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [area_apply,unit,cross_apply]

theorem entry_test (P : Mat) (i j) : unit i ⬝ᵥ P *ᵥ unit j = P i j := by
  simp [unit,single_dotProduct]

theorem area_transform (P : Mat) (b : Space) :
    P * areaMatrix (b ᵥ* P) * Pᵀ = P.det • areaMatrix b := by
  ext i j
  rw [← entry_test (P * areaMatrix (b ᵥ* P) * Pᵀ) i j,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    mulVec_transpose,area_cross,triple_frame,mul_comm,Matrix.smul_apply,smul_eq_mul]
  rw [← entry_test (areaMatrix b),area_cross]

variable {Z W : Mat}

theorem gram_symm (Z : Mat) : (gram Z)ᵀ = gram Z := by
  simp [gram,transpose_mul]

theorem metric_symm (Z : Mat) : (metric Z)ᵀ = metric Z := by
  rw [metric,transpose_smul,gram_symm]

theorem dual_symm (Z W : Mat) : (dual Z W)ᵀ = dual Z W := by
  simp [dual,transpose_mul]

theorem dual_weight (h : Z * W = 1) :
    (Z.det⁻¹ ^ 2) • dual Z W * gram Z = 1 := by
  have l := mul_eq_one_comm.mp (inverse_metric h)
  rw [metric,mul_smul_comm,← smul_mul_assoc] at l
  exact l

theorem raise_electric (h : Z * W = 1) (x : Space) :
    (Z.det⁻¹ ^ 2) • (dual Z W *ᵥ (gram Z *ᵥ x)) = x := by
  rw [mulVec_mulVec,← smul_mulVec,← smul_mul_assoc,dual_weight h,one_mulVec]

theorem raise_magnetic (h : Z * W = 1) (b : Space) :
    (Z.det⁻¹ ^ 2) • (dual Z W * areaMatrix b * (dual Z W)ᵀ) =
    areaMatrix (gram Z *ᵥ b) := by
  have m := area_transform (dual Z W) (b ᵥ* metric Z)
  rw [vecMul_vecMul,inverse_metric h,vecMul_one] at m
  have e := congrArg det (inverse_metric h)
  rw [det_mul,metric_det h,det_one] at e
  have l : b ᵥ* metric Z = (Z.det⁻¹ ^ 2) • (gram Z *ᵥ b) := by
    rw [← mulVec_transpose,metric_symm,metric,smul_mulVec]
  rw [m,l,area_scale,smul_smul,smul_smul,
    show Z.det⁻¹ ^ 2 * (dual Z W).det * (Z.det⁻¹ ^ 2) = 1 from by
      rw [← e]; ring,one_smul]

end
end Theory.CurvedMaxwell
