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

theorem align_three (L : Gradient) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ L w = size L ∧
      L (rotate w) = -(size L)/2 ∧ L (rotate (rotate w)) = -(size L)/2 := by
  obtain ⟨w,h,e⟩ := alignment L
  have a := linear_sum L w
  have b := linear_squares L w
  rw [e] at a
  rw [e,h,mul_one] at b
  have s : L (rotate w) = L (rotate (rotate w)) := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination 2*b -
      (L (rotate w) + L (rotate (rotate w)) - size L) * a
  exact ⟨w,h,e,by linarith only [a,s],by linarith only [a,s]⟩

theorem attained (H : Hessian) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ curvature H ≤ quadratic H z ∧
      quadratic H (rotate z) = curvature H ∧
      quadratic H (rotate (rotate z)) = curvature H := by
  obtain ⟨w,d,a,b,c⟩ := align_three (anisotropy H)
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  have v : ‖z‖ = 1 := by
    rw [← e,norm_pow] at d
    nlinarith only [d,norm_nonneg z]
  refine ⟨z,v,?_,?_,?_⟩
  · rw [expand,v,e,a,one_pow,mul_one,curvature]
    have l : 0 ≤ size (anisotropy H) := Real.sqrt_nonneg _
    linarith
  · rw [expand,rotation_norm,v,one_pow,mul_one,square_rotated,e,c,curvature]
    ring
  rw [expand,rotation_norm,rotation_norm,v,one_pow,mul_one,square_twice,e,b,curvature]
  ring

end
end Theory.SelfDualCorner
