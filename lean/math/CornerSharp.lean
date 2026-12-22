import math.CornerQuadratic

/-!
# The worst direction for an orbit of three quadratic variations

The minimum of the three values on the unit circle attains the
coefficient used for the local spectral estimate.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Set

theorem alignment (L : Gradient) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ L w = size L := by
  by_cases h : L = 0
  · subst L; exact ⟨1,norm_one,by simp [size]⟩
  let z : ℂ := ⟨L 1,L Complex.I⟩
  have e : ‖z‖^2 = (L 1)^2 + (L Complex.I)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,sq]
  have q : ‖z‖ = size L := by rw [size,← e,Real.sqrt_sq (norm_nonneg _)]
  have p := size_pos h
  refine ⟨(size L)⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),q,inv_mul_cancel₀ p.ne']
  have b : L z = size L^2 := by
    rw [components _ z,← q,e]
    simp [z,sq]
  rw [map_smul,smul_eq_mul,b,sq,inv_mul_cancel_left₀ p.ne']

end
end Theory.SelfDualCorner
