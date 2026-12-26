import Mathlib
import math.Irreducible

/-!
# Exact correction of finitely many linear readings

If the reading vectors of a sequence tend to a limit, one can
attain the limit exactly by corrections tending to zero in any
fixed linear normed observation of the functions. The functions
themselves need not converge.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

theorem correction {V E X : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (A : V →ₗ[ℝ] E) (B : V →ₗ[ℝ] X)
    {f : ℕ → V} {e : E} (h : Tendsto (fun n => A (f n)) atTop (𝓝 e)) :
    ∃ c : ℕ → V, (∀ n, A (f n - c n) = e) ∧
      Tendsto (fun n => B (c n)) atTop (𝓝 0) := by
  have p : e ∈ LinearMap.range A :=
    (LinearMap.range A).isClosed_of_finiteDimensional.mem_of_tendsto h
      (Eventually.of_forall fun n => ⟨f n,rfl⟩)
  obtain ⟨T,k⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have r (y : LinearMap.range A) : A (T y) = y :=
    congrArg Subtype.val (DFunLike.congr_fun k y)
  let y : ℕ → LinearMap.range A := fun n => A.rangeRestrict (f n) - ⟨e,p⟩
  have t : Tendsto y atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    have u := h.sub (tendsto_const_nhds (x:=e))
    rw [sub_self] at u
    exact u
  refine ⟨fun n => T (y n),fun n => ?_,?_⟩
  · rw [map_sub,r]
    exact sub_sub_cancel _ _
  · have u := ((B.comp T).continuous_of_finiteDimensional.tendsto 0).comp t
    rw [map_zero] at u
    exact u

def window (R : ℝ) := Icc (R-1) (R+1)

def jets (R : ℝ) : Submodule ℝ (ℝ → ℝ × ℝ) where
  carrier := {f | Continuous f ∧ (∀ r, HasDerivAt (fun x => (f x).1) (f r).2 r) ∧
    ∀ r ∉ window R, f r = 0}
  add_mem' {f g} a b := by
    refine ⟨a.1.add b.1,fun r => (a.2.1 r).add (b.2.1 r),fun r h => ?_⟩
    rw [Pi.add_apply,a.2.2 r h,b.2.2 r h,add_zero]
  zero_mem' := ⟨continuous_const,fun r => hasDerivAt_const r 0,fun _ _ => rfl⟩
  smul_mem' c f h := by
    refine ⟨continuous_const.smul h.1,fun r => (h.2.1 r).const_mul c,fun r p => ?_⟩
    rw [Pi.smul_apply,h.2.2 r p,smul_zero]

instance (R : ℝ) : CompactSpace (window R) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {R : ℝ}

def onWindow (R : ℝ) : jets R →ₗ[ℝ] C(window R,ℝ × ℝ) where
  toFun f := ⟨fun x => f.val x,f.property.1.comp continuous_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atCenter (R : ℝ) : jets R →ₗ[ℝ] ℝ × ℝ where
  toFun f := f.val R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem control (f : jets R) (r : ℝ) :
    |(f.val r).1| ≤ ‖onWindow R f‖ ∧ |(f.val r).2| ≤ ‖onWindow R f‖ := by
  by_cases h : r ∈ window R
  · have k : ‖f.val r‖ ≤ ‖onWindow R f‖ := (onWindow R f).norm_coe_le_norm ⟨r,h⟩
    rwa [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at k
  · simp [f.property.2.2 r h]

end
end Theory.EventGeometry.Spherical.Radial.Perturb
