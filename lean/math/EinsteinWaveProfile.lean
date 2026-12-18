import math.EinsteinWaveFrame
import math.EinsteinProfiles

/-!
# A smooth vacuum solution for each pair of smooth real functions

The plus and cross profiles can be specified independently. Both are
recoverable from the curvature, so all pairs except the zero pair give
nonflat metrics. These are exact solutions on the full coordinate space.
-/
namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Curvature Matrix
open AntiDeSitter (coord coord_deriv)

private theorem partial_two (i : Fin 4) : smoothD 4 i 2 = 0 := by
  rw [show (2 : SmoothFn 4) = 1 + 1 by norm_num,map_add]
  simp

variable (p q : Profile)

def shape : SmoothFn 4 :=
  p.field 0 * (coord 2 ^ 2 - coord 3 ^ 2) + q.field 0 * (2 * coord 2 * coord 3)

def plane : Wave (SmoothFn 4) where
  δ := smoothD 4
  commute := smoothD_commuting 4
  H := shape p q
  parallel := by
    simp [shape,Derivation.leibniz,Derivation.leibniz_pow,Profile.partial_field,coord_deriv,partial_two]

theorem first_x :
    smoothD 4 2 (shape p q) = 2 * (p.field 0 * coord 2 + q.field 0 * coord 3) := by
  simp [shape,Derivation.leibniz,Derivation.leibniz_pow,Profile.partial_field,coord_deriv,partial_two]
  ring

theorem first_y :
    smoothD 4 3 (shape p q) = 2 * (q.field 0 * coord 2 - p.field 0 * coord 3) := by
  simp [shape,Derivation.leibniz,Derivation.leibniz_pow,Profile.partial_field,coord_deriv,partial_two]
  ring

theorem second_x : smoothD 4 2 (smoothD 4 2 (shape p q)) = 2 * p.field 0 := by
  rw [first_x]
  simp [Derivation.leibniz,Profile.partial_field,coord_deriv,partial_two]

theorem mixed : smoothD 4 2 (smoothD 4 3 (shape p q)) = 2 * q.field 0 := by
  rw [first_y]
  simp [Derivation.leibniz,Profile.partial_field,coord_deriv,partial_two]

theorem second_y : smoothD 4 3 (smoothD 4 3 (shape p q)) = -(2 * p.field 0) := by
  rw [first_y]
  simp [Derivation.leibniz,Profile.partial_field,coord_deriv,partial_two]
  ring

theorem harmonic : (plane p q).laplacian = 0 := by
  simp only [laplacian,plane,second_x,second_y,add_neg_cancel]

theorem solution : (plane p q).patch.G = 0 :=
  ((plane p q).vacuum).mpr (harmonic p q)

theorem polarizations :
    let P := (plane p q).patch
    curvature P.δ P.connection 2 0 2 0 = -(2 * p.field 0) ∧
    curvature P.δ P.connection 2 0 3 0 = -(2 * q.field 0) ∧
    curvature P.δ P.connection 3 0 3 0 = 2 * p.field 0 := by
  dsimp only
  rw [transverse_curvature _ _ _ (.inl rfl) (.inl rfl),
    transverse_curvature _ _ _ (.inl rfl) (.inr rfl),
    transverse_curvature _ _ _ (.inr rfl) (.inr rfl)]
  simp only [plane,second_x,second_y,mixed,neg_neg,and_self]

theorem flat_iff : (plane p q).patch.Riem = 0 ↔
    (∀ t, p.fn t = 0) ∧ ∀ t, q.fn t = 0 := by
  rw [flat]
  have zero (a : SmoothFn 4) : 2 * a = 0 ↔ a = 0 := by
    rw [two_mul,add_eq_zero_iff_eq_neg]
    exact ⟨Curvature.eq_zero_of_eq_neg,by rintro rfl; simp⟩
  simp only [plane,second_x,second_y,mixed,neg_eq_zero,zero,Profile.field_zero]
  tauto

/-- A single closed witness with the same differential algebra and
coordinates as the smooth field theorem. -/
theorem curved_vacuum_exists :
    ∃ P : Patch 4 (SmoothFn 4), P.δ = smoothD 4 ∧
      (∀ x, ∃ E : Null.Form 3, Null.Frame ((point x).mapMatrix P.g) E) ∧
      P.G = 0 ∧ P.Ric = 0 ∧ P.Weyl ≠ 0 ∧ P.Riem ≠ 0 := by
  let W := plane (.const 1) (.const 0)
  have g : W.patch.G = 0 := solution _ _
  have r := W.einstein.symm.trans g
  have f : W.patch.Riem ≠ 0 := fun e => (one_ne_zero : (1 : ℝ) ≠ 0)
    (((flat_iff _ _).mp e).1 0)
  exact ⟨W.patch,rfl,fun x => ⟨_,W.signature (point x)⟩,g,r,
    fun w => f (W.patch.weyl_and_ricci.mpr ⟨w,r⟩),f⟩

end
end Theory.EinsteinGeometry.Wave
