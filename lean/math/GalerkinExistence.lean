import math.GalerkinLimit
import math.GalerkinFinite

/-!
# Global bounded weak solutions on a common invariant domain

The approximation is directed by all finite sets of test vectors.
No countability condition or common operator norm bound is required.
A uniqueness argument is still needed to promote these contractions
to reversible evolutions.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Submodule
open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D} (h : Law B)
  (a : ℝ) (x : H)
include h

theorem batch (s : Finset D) :
    ∃ ψ : ℝ → H, (∀ t, ‖ψ t‖ ≤ ‖x‖) ∧
      ∀ y ∈ s, ⟪ψ a,y.val⟫_ℂ = ⟪x,y.val⟫_ℂ ∧ Tests B ψ y := by
  let S := span ℂ (D.subtype '' (s : Set D))
  have f : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _
    (s.finite_toSet.image D.subtype)
  have u : S ≤ D := by
    apply span_le.mpr
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  refine ⟨fun t => (finite u a x B t).val,fun t => ?_,fun y hy => ?_⟩
  · exact (conserved u h a x t).le.trans (S.norm_orthogonalProjectionOnto_apply_le x)
  let z : S := ⟨y.val,subset_span ⟨y,hy,rfl⟩⟩
  exact ⟨initial_test u h a x z,projected u h a x z⟩

variable [CompleteSpace H]

theorem exists_weak (d : Dense (D : Set H)) :
    ∃ ψ : ℝ → H, ψ a = x ∧ Weak B ψ ∧ ∀ t, ‖ψ t‖ ≤ ‖x‖ := by
  choose f b q using batch h a x
  let U := Ultrafilter.of (atTop : Filter (Finset D))
  choose ψ w l using fun t => weak_limit U (norm_nonneg x) (fun i => b i t)
  have e (y : D) : ∀ᶠ i : Finset D in (U : Filter (Finset D)), y ∈ i := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({y} : Finset D)] with i hi
    exact hi (Finset.mem_singleton_self y)
  have g (y : D) : ∀ᶠ i : Finset D in (U : Filter (Finset D)), Tests B (f i) y := (e y).mono fun i hi => (q i y hi).2
  refine ⟨ψ,?_,pass h (norm_nonneg x) b g l,w⟩
  apply d.eq_of_inner_left ℂ
  intro y hy
  exact tendsto_nhds_unique (l a y) (tendsto_const_nhds.congr'
    ((e ⟨y,hy⟩).mono (fun i hi => (q i _ hi).1.symm)))

end
end Theory.Galerkin
