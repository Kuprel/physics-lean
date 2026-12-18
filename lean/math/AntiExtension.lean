import math.CyclicIsometry

/-! # Antiunitary extension of conjugate Gram data -/
namespace Theory.CPT
open CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Antiunitary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : H → H
  onto : Function.Surjective act
  flip : ∀ x y, ⟪act x,act y⟫_ℂ = ⟪y,x⟫_ℂ

namespace Antiunitary
instance : CoeFun (Antiunitary H) (fun _ => H → H) := ⟨act⟩

variable (T : Antiunitary H)
theorem add (x y : H) : T (x+y) = T x + T y := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨w,rfl⟩ := T.onto z
  rw [T.flip,inner_add_right,T.flip,T.flip,inner_add_left]

theorem smul (c : ℂ) (x : H) : T (c • x) = conj c • T x := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨w,rfl⟩ := T.onto z
  rw [T.flip,inner_smul_right,T.flip,inner_smul_left]

theorem norm (x : H) : ‖T x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),T.flip,← norm_eq_sqrt_re_inner]

theorem isometry : Isometry T := by
  apply Isometry.of_dist_eq
  intro x y
  have e : T (x-y) = T x - T y := by
    rw [eq_sub_iff_add_eq,← T.add,sub_add_cancel]
  rw [dist_eq_norm,← e,T.norm,dist_eq_norm]

theorem total {ι : Type*} {u : ι → H} (hu : Total u) : Total (fun i => T (u i)) := by
  intro x hx
  obtain ⟨y,rfl⟩ := T.onto x
  have e : y = 0 := hu y fun i => by
    rw [← inner_conj_symm,← T.flip,hx,map_zero]
  rw [e,← norm_eq_zero,T.norm,norm_zero]

theorem determine {ι : Type*} {u : ι → H} (hu : Total u) (S : Antiunitary H)
    (h : ∀ i, T (u i) = S (u i)) (x : H) : T x = S x := by
  apply sub_eq_zero.mp
  apply T.total hu
  intro i
  dsimp only
  rw [inner_sub_right,T.flip,h,S.flip,sub_self]

variable [CompleteSpace H]

/-- A temporary conjugation in an arbitrary orthonormal basis. -/
theorem conjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ∃ C : Antiunitary H, Function.Involutive C.act := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ H
  let C := fun x : H => b.repr.symm (star (b.repr x))
  have h : Function.Involutive C := by
    intro x
    simp [C]
  refine ⟨⟨C,h.surjective,?_⟩,h⟩
  intro x y
  rw [← b.repr.inner_map_map (C x) (C y), ← b.repr.inner_map_map y x]
  simp only [C,LinearIsometryEquiv.apply_symm_apply,lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp [RCLike.inner_apply,mul_comm]

theorem extension {ι : Type*} (u v : ι → H) (hu : Total u) (hv : Total v)
    (gram : ∀ i j, ⟪v i,v j⟫_ℂ = ⟪u j,u i⟫_ℂ) :
    ∃ T : Antiunitary H, ∀ i, T (u i) = v i := by
  obtain ⟨C,hC⟩ := conjugation H
  obtain ⟨U,e⟩ := CyclicIsometry.extension u (fun i => C (v i)) hu
    (fun i j => by rw [C.flip,gram])
  have sur : Function.Surjective U := LinearMap.range_eq_top.mp
    (full (C.total hv) (S := LinearMap.range U.toLinearMap)
      U.isometry.isClosedEmbedding.isClosed_range (fun i => ⟨u i,e i⟩))
  refine ⟨⟨C.act ∘ U,C.onto.comp sur,fun x y => (C.flip _ _).trans
    (U.inner_map_map y x)⟩,fun i => ?_⟩
  change C (U (u i)) = v i
  rw [e,hC]

end Antiunitary
end
end Theory.CPT
