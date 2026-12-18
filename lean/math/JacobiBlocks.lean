import math.JacobiPhase

/-!
# The position and momentum blocks of canonical evolution

Apply a Jacobi matrix solution to one initial displacement. Its path
and its scaled velocity solve the same first-order equation as phase
transport. In particular a pure position displacement propagates by
the parallel Jacobi matrix used to compute the area.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Weyl.Model Raychaudhuri
open scoped Matrix.Norms.Operator

variable {m : ℕ}

theorem force_compose (A B : Screen m) (x : Axis m) :
    (A*B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toLpLin_apply,mulVec_mulVec]

theorem force_one (x : Axis m) : (1 : Screen m).toEuclideanLin x = x := by
  simp

variable {K X Y : ℝ → Screen m} [NeZero m] (h : Continuous K) {r : ℝ}

theorem transport_column (hr : r ≠ 0) (d : ∀ t, Deviation X Y K t) (s t) (x : Axis m) :
    motion r h s t (point ((X s).toEuclideanLin x) (r • (Y s).toEuclideanLin x)) =
      point ((X t).toEuclideanLin x) (r • (Y t).toEuclideanLin x) := by
  apply QuadraticMotion.second_order r (K := fun t => (K t).toEuclideanLin)
    (force_continuous h) hr (x := fun t => (X t).toEuclideanLin x)
    (v := fun t => (Y t).toEuclideanLin x)
  · exact fun u => (forceMap x).hasFDerivAt.comp_hasDerivAt u (d u).velocity
  · intro u
    have dy := (forceMap x).hasFDerivAt.comp_hasDerivAt u (d u).law
    apply dy.congr_deriv
    change (-(K u * X u)).toEuclideanLin x = _
    rw [map_neg,LinearMap.neg_apply,force_compose]

theorem parallel_motion (hr : r ≠ 0) (s t) (x : Axis m) :
    motion r h s t (point x 0) =
      point ((J K s (1,0) t).toEuclideanLin x) (r • (V K s (1,0) t).toEuclideanLin x) := by
  have e := transport_column h hr (deviation h s (1,0)) s t x
  simpa only [(parallel_start h s).1,(parallel_start h s).2,force_one,map_zero,
    LinearMap.zero_apply,smul_zero] using e

theorem angular_motion (hr : r ≠ 0) (s t) (x : Axis m) :
    motion r h s t (point 0 (r • x)) =
      point ((J K s (0,1) t).toEuclideanLin x) (r • (V K s (0,1) t).toEuclideanLin x) := by
  have e := transport_column h hr (deviation h s (0,1)) s t x
  have e₀ : J K s (0,1) s = 0 := by simp [J,initial h]
  have e₁ : V K s (0,1) s = 1 := by simp [V,initial h]
  simpa only [e₀,e₁,force_one,map_zero,LinearMap.zero_apply] using e

end
end Theory.JacobiEvolution
