import FromAxioms.GraphDomination

/-!
# Integrability under the square-root substitution

Changing r to s² cancels the factor 1/√r in the common bound. Its
integrability follows from finiteness of the original relative entropy.
-/
namespace FromAxioms.RelativeGraph
open CutEntropy Set Real MeasureTheory
noncomputable section

theorem root_pull {f : Param → ℝ} (hf : Integrable f spectralMeasure) :
    Integrable (fun r : Param => f (root r)/(root r:ℝ)) spectralMeasure := by
  let F := fun t : ℝ => if h : 0 < t then f ⟨t,h⟩ else 0
  have hi : IntegrableOn F (Ioi 0) volume := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi,
      show F ∘ (Subtype.val : Param → ℝ) = f by
        funext t
        simp only [Function.comp_apply,F,dif_pos (show 0 < (t:ℝ) from t.property)]]
    exact hf
  have j := (integrableOn_Ioi_comp_rpow_iff' F (p:=(1/2:ℝ)) (by norm_num)).mpr hi
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi] at j
  apply j.congr
  refine ae_of_all _ fun r => ?_
  rw [Function.comp_apply,show (1/2:ℝ)-1 = -(1/2) by norm_num,
    Real.rpow_neg r.property.le,← Real.sqrt_eq_rpow,smul_eq_mul]
  simp only [F,dif_pos (Real.sqrt_pos.mpr r.property),root,div_eq_inv_mul]

theorem envelope_integrable {f : Param → ℝ} (hf : Integrable f spectralMeasure) :
    Integrable (envelope f) spectralMeasure :=
  root_pull ((hf.const_mul 20).add (integral_bound 88))

end
end FromAxioms.RelativeGraph
