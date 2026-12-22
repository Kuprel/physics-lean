import math.SliceSplit

/-!
# Real multilinearity of sharp vectors

Linearity holds in the spatial profiles, so two spacetime representatives
of one profile can be used interchangeably. Only ordinary products on
the imaginary axes are needed for the proof.
-/
namespace Theory.SliceLinear

open BulkDistribution (Test)
open SliceSections (sectionAt)

open SliceChain SliceTube

open HeatWords (domain)

open scoped InnerProductSpace
noncomputable section

variable {ι : Type} {s : ι → ℝ}

variable [Fintype ι] {z : ι → ℂ}

def weight (f : Test) := ‖sectionAt 0 f‖
def normalize (f : Test) := (weight f)⁻¹ • f

theorem recover (f : Test) : sectionAt 0 f = weight f • sectionAt 0 (normalize f) := by
  rw [normalize,map_smul,smul_smul]
  by_cases h : weight f = 0
  · rw [h,zero_mul,zero_smul]
    exact norm_eq_zero.mp h
  rw [mul_inv_cancel₀ h,one_smul]

theorem normalized (f : Test) : SliceInsertion.Ball 1 (normalize f) := by
  rw [SliceInsertion.Ball,normalize,map_smul,norm_smul,Real.norm_eq_abs,weight,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_le_one

def factors (w : Word ι) : ℝ := (w.map (fun a => weight a.2)).prod
def rescale (w : Word ι) : Word ι := w.map (fun a => (a.1,normalize a.2))
omit [Fintype ι] in
theorem factors_nonneg (w : Word ι) : 0 ≤ factors w := by
  induction w with
  | nil => simp [factors]
  | cons a w ih => exact mul_nonneg (norm_nonneg _) ih
omit [Fintype ι] in
theorem factors_sized (w : Word ι) : Sized 1 (rescale w) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact normalized _

end
end Theory.SliceLinear
