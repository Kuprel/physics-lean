import Mathlib
import math.Irreducible

/-!
# Simultaneous bounded weak limits

A bounded family of Hilbert vectors has a weak limit along any
ultrafilter. Convergence of the scalar tests determines the vector
by the Riesz representation theorem.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Metric InnerProductSpace
open scoped InnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : ℝ}

theorem scalar_limit (U : Ultrafilter J) {f : J → ℂ} (h : ∀ i, ‖f i‖ ≤ M) :
    ∃ z : ℂ, Tendsto f U (𝓝 z) := by
  obtain ⟨z,_,k⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds'
    (U.map f) (by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ i in U, f i ∈ closedBall 0 M
      exact Eventually.of_forall fun i => by simpa [mem_closedBall] using h i)
  rw [Ultrafilter.coe_map] at k
  exact ⟨z,k⟩

variable [CompleteSpace H]

theorem weak_limit (U : Ultrafilter J) {f : J → H} (m : 0 ≤ M) (h : ∀ i, ‖f i‖ ≤ M) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∀ y : H, Tendsto (fun i => ⟪f i,y⟫_ℂ) U (𝓝 ⟪v,y⟫_ℂ) := by
  have b (y : H) (i : J) : ‖⟪f i,y⟫_ℂ‖ ≤ M * ‖y‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  choose g l using fun y => scalar_limit U (b y)
  let A : H →ₗ[ℂ] ℂ := {
    toFun := g
    map_add' := fun x y => tendsto_nhds_unique (l (x+y))
      (by simp only [inner_add_right]; exact (l x).add (l y))
    map_smul' := fun c y => tendsto_nhds_unique (l (c • y))
      (by simp only [inner_smul_right,RingHom.id_apply,smul_eq_mul]; exact (l y).const_mul c) }
  have a (y : H) : ‖A y‖ ≤ M*‖y‖ :=
    le_of_tendsto (l y).norm (Eventually.of_forall (b y))
  let v := (toDual ℂ H).symm (A.mkContinuous M a)
  have e (y : H) : ⟪v,y⟫_ℂ = g y := toDual_symm_apply
  refine ⟨v,?_,fun y => by rw [e]; exact l y⟩
  by_cases o : v = 0
  · rwa [o,norm_zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr o)
  have p := a v
  change ‖g v‖ ≤ _ at p
  rw [← e,inner_self_eq_norm_sq_to_K,norm_pow] at p
  simpa [sq] using p

end
end Theory.Galerkin
