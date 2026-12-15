import FromAxioms.CyclicIsometry

/-!
# Completing a possibly degenerate local inner product

The canonical map may kill packets that vanish at the reference
momentum. Its image is dense. A group preserving the form acts
unitarily on the completion, even when the original space carried
an unrelated norm.
-/

namespace FromAxioms.GramCompletion
open UniformSpace CyclicIsometry
noncomputable section
universe u

variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable (C : PreInnerProductSpace.Core ℂ E)

structure Model (C : PreInnerProductSpace.Core ℂ E) where
  F : Type u
  [norm : NormedAddCommGroup F]
  [innerSpace : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  j : E →ₗ[ℂ] F
  dense : DenseRange j
  gram : ∀ x y, inner ℂ (j x) (j y) = C.inner x y

attribute [instance] Model.norm Model.innerSpace Model.complete

def build : Model C := by
  letI : PreInnerProductSpace.Core ℂ E := C
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore C
  exact {
    F := Completion E
    j := (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap
    dense := Completion.denseRange_coe
    gram := fun x y => Completion.inner_coe x y }

variable {C} (M : Model C)

theorem total : Total M.j := by
  intro x h
  have t : (fun y : M.F => inner ℂ y x) = fun _ => 0 :=
    M.dense.equalizer (continuous_id.inner continuous_const) continuous_const (funext h)
  exact inner_self_eq_zero.mp (congrFun t x)

variable {G : Type*} [Group G] (r : G →* Module.End ℂ E)
  (inv : ∀ g x, C.inner (r g x) (r g x) = C.inner x x)

include inv in
theorem extend :
    ∃ D : G →* (M.F ≃ₗᵢ[ℂ] M.F), ∀ g x, D g (M.j x) = M.j (r g x) := by
  have n (g : G) (x : E) : ‖M.j (r g x)‖ = ‖M.j x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),M.gram,inv,← M.gram,← norm_eq_sqrt_re_inner]
  have b (g : G) (x y : E) :
      inner ℂ (M.j x) (M.j y) = inner ℂ (M.j (r g x)) (M.j (r g y)) := by
    simp only [inner_eq_sum_norm_sq_div_four,← map_smul,← map_add,← map_sub,n]
  choose f hf using fun g => extension M.j (fun x => M.j (r g x)) (total M) (b g)
  have mult (a b : G) : f (a*b) = (f a).comp (f b) := by
    ext x
    apply determine (total M)
    intro z
    change f (a*b) (M.j z) = f a (f b (M.j z))
    rw [hf,hf,hf,map_mul,Module.End.mul_apply]
  have one : f 1 = LinearIsometry.id := by
    ext x
    apply determine (total M)
    intro z
    rw [hf,map_one]
    rfl
  have sur (g : G) : Function.Surjective (f g) := by
    intro y
    refine ⟨f g⁻¹ y,?_⟩
    change ((f g).comp (f g⁻¹)) y = y
    rw [← mult,mul_inv_cancel,one]
    rfl
  exact ⟨{
    toFun g := LinearIsometryEquiv.ofSurjective (f g) (sur g)
    map_one' := LinearIsometryEquiv.ext fun x => congrArg (fun T : M.F →ₗᵢ[ℂ] M.F => T x) one
    map_mul' a b := LinearIsometryEquiv.ext fun x =>
      congrArg (fun T : M.F →ₗᵢ[ℂ] M.F => T x) (mult a b) }, hf⟩

end
end FromAxioms.GramCompletion
