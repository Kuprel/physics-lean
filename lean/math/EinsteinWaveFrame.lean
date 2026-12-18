import math.EinsteinWaveVacuum
import math.EinsteinFromNull

/-!
# Lorentz signature of the exact wave metric

An explicit orthonormal basis works for all real values of the wave
profile. There is no smallness or sign condition.
-/
namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Curvature Matrix

def basis (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,0,0; -r-1/2,-r+1/2,0,0; 0,0,1,0; 0,0,0,1]

theorem lorentz (r : ℝ) : Null.Frame (metric r) (basis r) := by
  change (basis r)ᵀ * metric r * basis r = Null.metric 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Null.metric,metric,basis,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

variable {A : Type*} [CommRing A] [Algebra ℝ A] (W : Wave A)

theorem signature (x : A →ₐ[ℝ] ℝ) :
    Null.Frame (x.mapMatrix W.patch.g) (basis (x W.H)) := by
  have e : x.mapMatrix W.patch.g = metric (x W.H) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [AlgHom.mapMatrix_apply,patch,metric]
  rw [e]
  exact lorentz _

end
end Theory.EinsteinGeometry.Wave
