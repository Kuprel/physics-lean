import math.ChiralTraceLimit

/-!
# A bounded transition between two vectors

The sum of both directions is self-adjoint. A norm bound, an
isometric transport formula and continuity hold in any Hilbert space.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def switch (v w : H) := rankOne ℂ v w + rankOne ℂ w v

theorem switch_apply (v w x : H) : switch v w x = ⟪w,x⟫_ℂ • v + ⟪v,x⟫_ℂ • w := rfl

theorem switch_pair (v w x y : H) : ⟪switch v w x,y⟫_ℂ = ⟪x,switch v w y⟫_ℂ := by
  simp only [switch_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,inner_conj_symm]
  ring

theorem switch_map (U : H →ₗᵢ[ℂ] K) (v w x : H) :
    U (switch v w x) = switch (U v) (U w) (U x) := by
  rw [switch_apply,switch_apply,U.inner_map_map,U.inner_map_map,map_add,map_smul,map_smul]

theorem switch_bound (v w : H) : ‖switch v w‖ ≤ 2*‖v‖*‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_rankOne,norm_rankOne]
  exact le_of_eq (by ring)

theorem switch_distance (v w u : H) : dist (switch v w) (switch v u) ≤ 2*‖v‖*dist w u := by
  rw [dist_eq_norm,dist_eq_norm]
  have e : switch v w - switch v u = switch v (w-u) := by
    ext x
    simp only [sub_apply,switch_apply,inner_sub_left,sub_smul,smul_sub]
    abel
  rw [e]
  exact switch_bound v _

theorem uniformly (v : H) : UniformContinuous (switch v) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨2*‖v‖,by positivity⟩) (switch_distance v)).uniformContinuous

theorem switch_zero (v : H) : switch v 0 = 0 := by
  ext x
  simp [switch_apply]

theorem switch_on_first (v w : H) (h : ‖v‖ = 1) (e : ⟪w,v⟫_ℂ = 0) :
    switch v w v = w := by
  simp [switch_apply,e,inner_self_eq_norm_sq_to_K,h]

end
end Theory.KaluzaKlein
