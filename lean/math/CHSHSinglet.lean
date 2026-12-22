import math.CHSHExtract

/-!
# The singlet projection and the gap on its orthogonal complement
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem normalize_aux {v : H} (hv : ‖v‖ = 1) (x : H) :
    ∃ u : H, ‖u‖ = 1 ∧ x = (‖x‖:ℂ) • u := by
  by_cases hx : x = 0
  · exact ⟨v,hv,by simp [hx]⟩
  have p : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have q : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast p
  refine ⟨(‖x‖:ℂ)⁻¹ • x,?_,(smul_inv_smul₀ q x).symm⟩
  rw [norm_smul,norm_inv,norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ p]

theorem triangle {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by simpa [dist_eq_norm] using dist_triangle x y z

end
end Theory.Rigidity
