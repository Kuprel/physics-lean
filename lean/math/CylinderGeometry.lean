import math.CylinderSlice
import math.AdSFrameRigidity

/-!
# Operational identification of the equal-time geometry

Every pair of points lies on a complete unit-speed line. At fixed
dimension, equality of all labelled probabilities is equivalent to
one isometry of the whole sheet matching the two families.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Real EuclideanWord.SU2Haar
open scoped InnerProductSpace Quaternion

def line (x : Sphere) (t : ℝ) : Slice where
  time := cosh t
  vec := sinh t • (x:ℍ)
  pos := cosh_pos t
  unit := by
    rw [norm_smul, norm_su2, mul_one, Real.norm_eq_abs, sq_abs, cosh_sq_sub_sinh_sq]

theorem line_dist (x : Sphere) (s t : ℝ) : dist (line x s) (line x t) = |s-t| := by
  have h : cosh (dist (line x s) (line x t)) = cosh |s-t| := by
    rw [Rapidity.cosh_dist, cosh_abs, cosh_sub]
    simp only [Rapidity.pairing, line, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_su2,one_pow,mul_one]
    rw [mul_comm (sinh t)]
  exact (arcosh_cosh dist_nonneg).symm.trans
    ((congrArg arcosh h).trans (arcosh_cosh (abs_nonneg _)))

theorem line_onto (u : Slice) : ∃ x, line x (dist u Rapidity.origin) = u := by
  have a : cosh (dist u Rapidity.origin) = u.time := by
    rw [Rapidity.cosh_dist]
    simp [Rapidity.pairing,Rapidity.origin]
  have b : sinh (dist u Rapidity.origin) = ‖u.vec‖ := by
    change sinh (Rapidity.length _ _) = _
    rw [Rapidity.length_sinh]
    simp [Rapidity.frame,Rapidity.origin]
  obtain ⟨x,hx⟩ := radial_direction u.vec
  exact ⟨x,Rapidity.same a (show sinh (dist u Rapidity.origin) • (x:ℍ) = u.vec by rw [b]; exact hx.symm)⟩

theorem geodesic (u v : Slice) : ∃ γ : ℝ → Slice, Isometry γ ∧ γ 0 = u ∧ γ (dist u v) = v := by
  let S := Rapidity.shift u
  have hz : S Rapidity.origin = u := Rapidity.flip_origin _
  have hu : S.symm u = Rapidity.origin := S.symm_apply_eq.mpr hz.symm
  obtain ⟨x,h⟩ := line_onto (S.symm v)
  rw [← hu, S.symm.dist_eq, dist_comm] at h
  refine ⟨S ∘ line x,S.isometry.comp (Isometry.of_dist_eq ?_),?_,?_⟩
  · intro a b
    rw [line_dist,Real.dist_eq]
  · have z : line x 0 = Rapidity.origin := Rapidity.same (by simp [line,Rapidity.origin])
      (by simp [line,Rapidity.origin])
    rw [Function.comp_apply,z,hz]
  rw [Function.comp_apply,h,S.apply_symm_apply]

variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem geometry_iff (B : Model H) (D : Model K) (p : ℕ) (r s : I → Radius) (x y : I → Sphere) :
    (∀ i j, B.compareAt p (r i) (r j) (x i) (x j) =
      D.compareAt p (s i) (s j) (y i) (y j)) ↔
    ∃ T : Slice ≃ᵢ Slice, ∀ i, T (point (r i) (x i)) = point (s i) (y i) := by
  constructor
  · intro h
    apply Rapidity.rigid (fun i => point (r i) (x i)) (fun i => point (s i) (y i))
    intro i j
    rw [← B.reconstruct p, ← D.reconstruct p, h]
  rintro ⟨T,h⟩ i j
  rw [B.slice_probability,D.slice_probability,← h, ← h, T.dist_eq]

end
end Theory.Cylinder

