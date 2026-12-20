import math.TimeEdge

/-!
# Time boundary values from diagonal amplitudes

The evolution at nonzero time is not assumed self-adjoint. The
complex polarization identity recovers each off-diagonal amplitude.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open Complex
open scoped InnerProductSpace

variable {f g : ℝ → ℂ}

theorem Boundary.sub (hf : Boundary f) (hg : Boundary g) :
    Boundary (fun t => f t - g t) := by
  obtain ⟨F,V,h,a,b⟩ := hf
  obtain ⟨G,W,k,c,d⟩ := hg
  exact ⟨fun z => F z - G z, fun z => V z - W z,fun z hz => (h z hz).sub (k z hz),
    by simp [a,c],fun t => by simp only [b,d]⟩

theorem Boundary.mul (c : ℂ) (hf : Boundary f) : Boundary (fun t => c * f t) := by
  obtain ⟨F,V,h,a,b⟩ := hf
  exact ⟨fun z => c * F z, fun z => c * V z,fun z hz => (h z hz).const_mul c,
    by simp [a],fun t => by simp only [b]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Stone.Flow H}

def diagonal (F : Stone.Flow H) (x : H) (t : ℝ) := ⟪x,F.U (-t) x⟫_ℂ

omit [CompleteSpace H] in
theorem polarize (u v : H) (t : ℝ) :
    ⟪u,F.U (-t) v⟫_ℂ = 4⁻¹ * (diagonal F (u+v) t - diagonal F (u-v) t -
      I * (diagonal F (u + I • v) t - diagonal F (u - I • v) t)) := by
  simp only [diagonal, map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
    inner_smul_left,inner_add_right,inner_sub_right,inner_smul_right,conj_I]
  ring_nf
  simp only [I_sq]
  ring

theorem diagonal_suffices (h : ∀ x, Boundary (diagonal F x)) : Admissible F := by
  intro P v
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective P
  simp only [InnerProductSpace.toDual_apply_apply, polarize]
  exact (((h _).sub (h _)).sub (((h _).sub (h _)).mul I)).mul _

end
end Theory.TimeEdge
