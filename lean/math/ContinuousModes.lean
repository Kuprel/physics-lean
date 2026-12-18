import math.LightModes

/-!
# The dense space of trigonometric polynomials in the little-group fiber
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open CompactMoments

def core : Submodule ℂ Fiber := Submodule.span ℂ (Set.range LightModes.wave)

def basis (k : ℤ) : core :=
  ⟨LightModes.wave k,Submodule.subset_span (Set.mem_range_self _)⟩

theorem basis_ne (k : ℤ) : basis k ≠ 0 :=
  fun h => nonzero k (congrArg Subtype.val h)

theorem modes_span : Dense (Submodule.span ℂ (Set.range mode) : Set C(Circle,ℂ)) := by
  let S := Submodule.span ℂ (Set.range mode)
  have up (k : ℤ) : raises mode (mode k) := by
    intro j
    refine ⟨k+j,1,?_⟩
    rw [one_smul]
    ext1 z
    simp only [ContinuousMap.mul_apply,mode_apply,zpow_add₀ (Circle.coe_ne_zero z)]
  have down : star (mode 1) = mode (-1) := by
    ext1 z
    simp [mode_apply,← Circle.coe_inv_eq_conj]
  have h : (multipliers S).topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro x y ne
    refine ⟨mode 1,⟨mode 1,⟨preserves (up _),preserves (by rw [down]; exact up _)⟩,rfl⟩,?_⟩
    simpa [mode_apply] using (show (x:ℂ) ≠ y from fun e => ne (Circle.ext e))
  have one : (1:C(Circle,ℂ)) ∈ S :=
    Submodule.subset_span ⟨0,by ext1; simp [mode_apply]⟩
  intro f
  have m : f ∈ (multipliers S).topologicalClosure := h.symm ▸ StarSubalgebra.mem_top
  apply closure_mono (s := (multipliers S : Set C(Circle,ℂ))) _ m
  exact fun g hg => (mul_one g) ▸ hg.1 1 one

theorem dense : Dense (core : Set Fiber) := by
  let T : C(Circle,ℂ) →L[ℂ] Fiber := ContinuousMap.toLp 2 σ ℂ
  have tr : DenseRange T := ContinuousMap.toLp_denseRange ℂ σ ℂ (by norm_num)
  have sub : Submodule.span ℂ (Set.range mode) ≤ core.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have e : T (mode k) = LightModes.wave k :=
      Lp.ext ((ContinuousMap.coeFn_toLp σ (mode k)).trans (sample k).symm)
    change T (mode k) ∈ core
    rw [e]
    exact (basis k).property
  intro x
  refine closure_minimal (t := closure (core : Set Fiber)) ?_ isClosed_closure (tr x)
  rintro _ ⟨f,rfl⟩
  exact closure_minimal (t := T ⁻¹' closure (core : Set Fiber))
    (fun _ hg => subset_closure (sub hg : T _ ∈ core))
    (isClosed_closure.preimage T.continuous) (modes_span f)

theorem on_basis {W : Type*} [AddCommGroup W] [Module ℂ W] {P Q : core →ₗ[ℂ] W}
    (h : ∀ k, P (basis k) = Q (basis k)) : P = Q := by
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span ℂ (Set.range LightModes.wave) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    exact h k
  | zero => exact (map_zero P).trans (map_zero Q).symm
  | add x y hx hy ex ey =>
    change P (⟨x,hx⟩ + ⟨y,hy⟩) = Q (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,ex,ey]
  | smul c x hx ex =>
    change P (c • ⟨x,hx⟩) = Q (c • ⟨x,hx⟩)
    rw [map_smul,map_smul,ex]


end
end Theory.ContinuousGenerators
