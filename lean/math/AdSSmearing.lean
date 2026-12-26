import Mathlib
import math.Irreducible

/-!
# Smearing an orthonormal family of boundary modes

The reconstruction is valid for any exhaustion on which the scalar series
converges. The kernel itself need not be an L² function at a bulk point.
Square-summability of its coefficients gives the stronger L² statement.
-/

namespace Theory.AdSSmearing
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : J → H} {c : J → ℂ} {f : H}

def finiteKernel (B : J → H) (v : J → ℂ) (s : Finset J) :=
  ∑ i ∈ s, conj (v i) • B i

theorem projection (hb : Orthonormal ℂ B) (hf : HasSum (fun i => c i • B i) f) (i : J) :
    ⟪B i, f⟫_ℂ = c i := by
  classical
  have h : HasSum (fun j => ⟪B i,c j • B j⟫_ℂ) ⟪B i,f⟫_ℂ :=
    (innerSL ℂ (B i)).hasSum hf
  have h' : HasSum (fun j => ⟪B i,c j • B j⟫_ℂ) ⟪B i,c i • B i⟫_ℂ := by
    refine hasSum_single i (fun j hj => ?_)
    rw [inner_smul_right,hb.2 hj.symm,mul_zero]
  simpa [inner_smul_right,hb.1 i] using h.unique h'

theorem truncate (hb : Orthonormal ℂ B) (hf : HasSum (fun i => c i • B i) f)
    (v : J → ℂ) (s : Finset J) :
    ⟪finiteKernel B v s, f⟫_ℂ = ∑ i ∈ s, v i * c i := by
  rw [finiteKernel,sum_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [inner_smul_left,projection hb hf,starRingEnd_self_apply]

theorem reconstruct (hb : Orthonormal ℂ B) (hf : HasSum (fun i => c i • B i) f)
    {v : J → ℂ} {L : ℂ} {I : Type*} {l : Filter I} {s : I → Finset J}
    (hv : Tendsto (fun n => ∑ i ∈ s n, v i * c i) l (𝓝 L)) :
    Tendsto (fun n => ⟪finiteKernel B v (s n), f⟫_ℂ) l (𝓝 L) := by
  simp only [truncate hb hf]
  exact hv

variable [CompleteSpace H]

theorem synthesis (hb : Orthonormal ℂ B) (hc : Summable (fun i => ‖c i‖^2)) :
    Summable (fun i => c i • B i) :=
  (hb.orthogonalFamily.summable_iff_norm_sq_summable c).mpr hc

theorem kernel (hb : Orthonormal ℂ B) (hf : HasSum (fun i => c i • B i) f)
    (v : J → ℂ) (hv : Summable (fun i => ‖v i‖^2)) :
    ∃ K : H, HasSum (fun i => conj (v i) • B i) K ∧
      HasSum (fun i => v i * c i) ⟪K,f⟫_ℂ := by
  obtain ⟨K,hK⟩ := synthesis (c := fun i => conj (v i)) hb (by simpa using hv)
  refine ⟨K,hK,?_⟩
  have h : Tendsto (fun s => ⟪finiteKernel B v s,f⟫_ℂ) atTop (𝓝 ⟪K,f⟫_ℂ) :=
    (show Tendsto (finiteKernel B v) atTop (𝓝 K) from hK).inner tendsto_const_nhds
  simp only [truncate hb hf] at h
  exact h

end
end Theory.AdSSmearing
