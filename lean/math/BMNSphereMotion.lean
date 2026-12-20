import math.BMNSphereChart
import math.BMNTravel
import Mathlib.Tactic.Module

/-!
# A circular polarization and its two independent traveling phases
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real
open scoped RealInnerProductSpace

def axis (i : Fin 4) : Transverse := EuclideanSpace.single i 1
def radial (x : ℝ) := cos x • axis 0 + sin x • axis 1
def along (x : ℝ) := -sin x • axis 0 + cos x • axis 1

theorem radial_dot (x y : ℝ) : ⟪radial x,radial y⟫ = cos (x-y) := by
  simp [radial,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,axis,EuclideanSpace.inner_single_left,cos_sub]
  ring

theorem along_dot (x y : ℝ) : ⟪along x,along y⟫ = cos (x-y) := by
  simp [along,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,axis,EuclideanSpace.inner_single_left,cos_sub]
  ring

theorem radial_deriv {f : ℝ → ℝ} {d r : ℝ} (h : HasDerivAt f d r) :
    HasDerivAt (fun z => radial (f z)) (d • along (f r)) r := by
  apply ((h.cos.smul_const (axis 0)).add (h.sin.smul_const (axis 1))).congr_deriv
  unfold along
  module

structure Pair where
  a : ℝ
  b : ℝ
  φ : ℝ
  ψ : ℝ

def Pair.left (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) := w*t+n*σ+p.φ
def Pair.right (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) := w*t-n*σ+p.ψ

def field (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :=
  (√w)⁻¹ • (p.a • radial (p.left w n t σ) + p.b • radial (p.right w n t σ))

def momentum (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :=
  (w/√w) • (p.a • along (p.left w n t σ) + p.b • along (p.right w n t σ))

def gradient (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :=
  ((n:ℝ)/√w) • (p.a • along (p.left w n t σ) - p.b • along (p.right w n t σ))

theorem field_time (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :
    HasDerivAt (fun r => field p w n r σ) (momentum p w n t σ) t := by
  have a : HasDerivAt (fun r => p.left w n r σ) w t := by
    simpa [Pair.left] using! (((hasDerivAt_id' t).const_mul w).add_const (n*σ)).add_const p.φ
  have b : HasDerivAt (fun r => p.right w n r σ) w t := by
    simpa [Pair.right] using! (((hasDerivAt_id' t).const_mul w).sub_const (n*σ)).add_const p.ψ
  apply ((((radial_deriv a).const_smul p.a).add
    ((radial_deriv b).const_smul p.b)).const_smul (√w)⁻¹).congr_deriv
  unfold momentum
  module

theorem field_space (p : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :
    HasDerivAt (field p w n t) (gradient p w n t σ) σ := by
  have a : HasDerivAt (p.left w n t) (n:ℝ) σ := by
    simpa only [mul_one] using! (((hasDerivAt_id' σ).const_mul (n:ℝ)).const_add (w*t)).add_const p.φ
  have b : HasDerivAt (p.right w n t) (-(n:ℝ)) σ := by
    simpa only [mul_one] using! (((hasDerivAt_id' σ).const_mul (n:ℝ)).const_sub (w*t)).add_const p.ψ
  apply ((((radial_deriv a).const_smul p.a).add
    ((radial_deriv b).const_smul p.b)).const_smul (√w)⁻¹).congr_deriv
  unfold gradient
  module

end
end Theory.PlaneWave.Sphere
