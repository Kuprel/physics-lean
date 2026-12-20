import math.EuclideanWordConverse
import math.SourceWords

/-!
# Real-time cyclicity follows from separated imaginary-time cyclicity
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Submodule CyclicDictionary CyclicIsometry SpatialSource
open scoped InnerProductSpace

namespace Sample
variable {X : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : Sample X E} (m : M.Cyclic)

abbrev physical := alphabet (time m) M.A id

def invisible : Submodule ℂ E where
  carrier := {y | ∀ w, ⟪word (physical m) M.Ω w,y⟫_ℂ = 0}
  zero_mem' _ := inner_zero_right _
  add_mem' {x y} hx hy w := by rw [inner_add_right,hx,hy,add_zero]
  smul_mem' c x hx w := by rw [inner_smul_right,hx,mul_zero]

theorem invisible_closed : IsClosed (invisible m : Set E) := by
  change IsClosed {y | ∀ w, ⟪word (physical m) M.Ω w,y⟫_ℂ = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem invisible_time (t : ℝ) {x : E} (hx : x ∈ invisible m) :
    (time m).U t x ∈ invisible m := by
  intro w
  rw [Stone.move]
  exact hx (.inl (-t) :: w)

theorem invisible_A (i : X) {x : E} (hx : x ∈ invisible m) : M.A i x ∈ invisible m := by
  intro w
  exact ((M.positive i).isSymmetric _ x).symm.trans (hx (.inr i :: w))

theorem invisible_step {x : E} (hx : x ∈ invisible m) : M.T x ∈ invisible m := by
  let S := invisible m
  let : CompleteSpace S := (invisible_closed m).completeSpace_coe
  let : S.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace S
  have p (t : ℝ) (v : E) :
      S.starProjection ((time m).U t v) = (time m).U t (S.starProjection v) := by
    apply eq_starProjection_of_mem_orthogonal (invisible_time m t (S.starProjection_apply_mem v))
    rw [← map_sub]
    apply (S.mem_orthogonal _).mpr
    intro y hy
    rw [Stone.move]
    exact (S.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal v) _
      (invisible_time m (-t) hy)
  have e (t : ℝ) (v : E) :
      S.reflection ((time m).U t v) = (time m).U t (S.reflection v) := by
    rw [reflection_apply,reflection_apply,p,map_sub,map_nsmul]
  apply (S.reflection_eq_self_iff _).mp
  rw [lower_time m m e,reflection_mem_subspace_eq_self hx]

theorem invisible_letter (a : Symbol X) {x : E} (hx : x ∈ invisible m) :
    M.letters a x ∈ invisible m := by
  cases a with
  | none => exact invisible_step m hx
  | some i => exact invisible_step m (invisible_A m i (invisible_step m hx))

theorem real_total : Total (word (physical m) M.Ω) := by
  intro y hy
  apply m
  intro w
  change y ∈ invisible m at hy
  induction w generalizing y with
  | nil => exact hy []
  | cons a w ih =>
    change ⟪M.letters a (M.state w),y⟫_ℂ = 0
    rw [M.paired a]
    exact ih _ (invisible_letter m a hy)

end Sample

end
end Theory.EuclideanWord
