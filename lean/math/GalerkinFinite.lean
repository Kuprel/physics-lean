import math.GalerkinTrace
import math.SchrodingerSeries

/-!
# Projected evolutions satisfying the retained tests exactly

Compress the generator to any finite-dimensional subspace of the
test domain. Start at the orthogonal projection of the desired vector.
Neither the norm bound nor the equations on the retained test vectors
depend on the size of the compression.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Submodule SchrodingerMath.Series
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (B : ℝ → Module.End ℂ D)
  {S : Submodule ℂ H} [FiniteDimensional ℂ S] (u : S ≤ D)

def compression (t : ℝ) : S →L[ℂ] S :=
  LinearMap.toContinuousLinearMap
    (-(S.orthogonalProjectionOnto.toLinearMap.comp (D.subtype.comp ((B t).comp (inclusion u)))))

theorem apply (t : ℝ) (y : S) :
    compression B u t y = -S.orthogonalProjectionOnto (B t (inclusion u y)).val := rfl

variable {B} (h : Law B)
include h

theorem regular : Regular (compression B u) :=
  fun y => (S.orthogonalProjectionOnto.continuous.comp (h.continuous (inclusion u y))).neg

theorem pairing (t : ℝ) (y z : S) :
    ⟪compression B u t y,z⟫_ℂ = ⟪y.val,(B t (inclusion u z)).val⟫_ℂ := by
  rw [apply,inner_neg_left,S.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact neg_eq_of_add_eq_zero_right (h.skew t (inclusion u y) (inclusion u z))

theorem skew (t : ℝ) (y z : S) :
    ⟪compression B u t y,z⟫_ℂ + ⟪y,compression B u t z⟫_ℂ = 0 := by
  rw [pairing u h,apply,inner_neg_right,S.inner_orthogonalProjectionOnto_eq_of_mem_left,
    add_neg_cancel]

variable (a : ℝ) (x : H)

def finite (B : ℝ → Module.End ℂ D) (t : ℝ) :=
  solution (compression B u) a (S.orthogonalProjectionOnto x) t

theorem conserved (t : ℝ) : ‖finite u a x B t‖ = ‖S.orthogonalProjectionOnto x‖ := by
  have p (s : ℝ) : HasDerivAt (fun r => ⟪finite u a x B r,finite u a x B r⟫_ℂ) 0 s := by
    have d := rate a (S.orthogonalProjectionOnto x) (regular u h) s
    exact (d.inner ℂ d).congr_deriv (by rw [add_comm]; exact skew u h s _ _)
  have q := is_const_of_deriv_eq_zero (fun s => (p s).differentiableAt)
    (fun s => (p s).deriv) t a
  have w : finite u a x B a = _ := initial a (S.orthogonalProjectionOnto x) (regular u h)
  rw [w,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at q
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast q)

theorem projected (y : S) :
    Tests B (fun r => (finite u a x B r).val) (inclusion u y) := by
  intro t
  have d := rate a (S.orthogonalProjectionOnto x) (regular u h) t
  apply (d.inner ℂ (hasDerivAt_const t y)).congr_deriv
  rw [inner_zero_right,zero_add,pairing u h]
  rfl

theorem initial_test (y : S) :
    ⟪(finite u a x B a).val,y.val⟫_ℂ = ⟪x,y.val⟫_ℂ := by
  rw [finite,initial a _ (regular u h)]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_right y x

end
end Theory.Galerkin
