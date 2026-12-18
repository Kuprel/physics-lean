import math.QuadraticMotion
import math.JacobiEvolution

/-!
# Hamiltonian phase flow of a tidal field

The position variable obeys the geodesic deviation equation and
the canonical momentum is the velocity times a fixed scale. A
symmetric tidal tensor gives a symplectic flow in any dimension.
The construction never inverts a position block.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Weyl Weyl.Model
open scoped Matrix.Norms.Operator InnerProductSpace

abbrev Axis (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Phase (m : ℕ) := Points (Axis m)

variable {m : ℕ} {K : ℝ → Screen m} (r : ℝ)

def forceMap (x : Axis m) : Screen m →L[ℝ] Axis m :=
  LinearMap.toContinuousLinearMap {
    toFun A := A.toEuclideanLin x
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem force_continuous (h : Continuous K) (x : Axis m) :
    Continuous (fun t => (K t).toEuclideanLin x) := (forceMap x).continuous.comp h

theorem force_symmetric {A : Screen m} (h : A.IsSymm) : A.toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  ext i j
  simpa using h.apply i j

variable [NeZero m] (h : Continuous K)

def motion : Motion (Phase m) :=
  QuadraticMotion.motion r (K := fun t => (K t).toEuclideanLin) (force_continuous h)

theorem canonical_motion (hs : ∀ t, (K t).IsSymm) :
    Canonical (canonical (Axis m)) (motion r h) :=
  QuadraticMotion.canonical_motion r (K := fun t => (K t).toEuclideanLin)
    (force_continuous h) (fun t => force_symmetric (hs t))

theorem phase_start (s) (z : Phase m) : motion r h s s z = z :=
  QuadraticMotion.phase_start r (K := fun t => (K t).toEuclideanLin) (force_continuous h) s z

theorem position_rate (s t) (z : Phase m) :
    HasDerivAt (fun u => (motion r h s u z).fst) (r⁻¹ • (motion r h s t z).snd) t :=
  QuadraticMotion.position_rate r (K := fun t => (K t).toEuclideanLin) (force_continuous h) s t z

theorem momentum_rate (s t) (z : Phase m) :
    HasDerivAt (fun u => (motion r h s u z).snd)
      (-(r • (K t).toEuclideanLin (motion r h s t z).fst)) t :=
  QuadraticMotion.momentum_rate r (K := fun t => (K t).toEuclideanLin) (force_continuous h) s t z

theorem velocity_rate (hr : r ≠ 0) (s t) (z : Phase m) :
    HasDerivAt (fun u => r⁻¹ • (motion r h s u z).snd)
      (-((K t).toEuclideanLin (motion r h s t z).fst)) t :=
  QuadraticMotion.velocity_rate r (K := fun t => (K t).toEuclideanLin) (force_continuous h) hr s t z

end
end Theory.JacobiEvolution
