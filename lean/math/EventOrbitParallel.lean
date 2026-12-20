import math.EventOrbitConnection

/-!
# A parallel rest frame on the circular geodesic

The inferred tidal force acts in a nonrotating laboratory frame.
The angle here is derived from the Levi-Civita connection.
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Matrix Real

variable (C : Circle)

def rotate (t : ℝ) : Mat :=
  !![cos (C.angularRate*t),0,sin (C.angularRate*t);
    0,1,0;
    -sin (C.angularRate*t),0,cos (C.angularRate*t)]

theorem rotate_zero : C.rotate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate]

theorem orthogonal (t : ℝ) : C.rotate t * (C.rotate t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate,Matrix.mul_apply,
    Fin.sum_univ_succ] <;> nlinarith [sin_sq_add_cos_sq (C.angularRate*t)]

def turn (x : Axis) : Axis := ![C.angularRate*x 2,0,-C.angularRate*x 0]

theorem derivative (x : Axis) (t : ℝ) :
    HasDerivAt (fun s => C.rotate s *ᵥ x) (C.turn (C.rotate t *ᵥ x)) t := by
  have k : HasDerivAt (fun s => C.angularRate*s) C.angularRate t := by
    simpa using (hasDerivAt_id' t).const_mul C.angularRate
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [turn,rotate,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · apply ((k.cos.mul_const (x 0)).add (k.sin.mul_const (x 2))).congr_deriv
    ring
  · exact hasDerivAt_const _ _
  · apply ((k.sin.mul_const (x 0)).neg.add (k.cos.mul_const (x 2))).congr_deriv
    ring

def parallelFrame (x : Axis) (t : ℝ) := C.localFrame (rest (C.rotate t *ᵥ x))

theorem frame_metric (x y : Axis) (t : ℝ) :
    C.lower (C.parallelFrame x t) ⬝ᵥ C.parallelFrame y t = x ⬝ᵥ y := by
  have a (p q : Axis) : eta (rest p) (rest q) = p ⬝ᵥ q := by
    simp [eta,rest,dotProduct,Fin.sum_univ_succ]
    ring
  unfold parallelFrame localFrame
  rw [C.static_isometry,Observer.isometry,a,← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (C.orthogonal t),Matrix.one_mulVec]

theorem frame_orthogonal (x : Axis) (t : ℝ) :
    C.lower (C.parallelFrame x t) ⬝ᵥ C.velocityVector = 0 := by
  unfold parallelFrame velocityVector localFrame
  rw [C.static_isometry,Observer.isometry]
  simp [rest,eta]

theorem parallel (x : Axis) (t : ℝ) :
    HasDerivAt (C.parallelFrame x) (-C.along t (C.parallelFrame x t)) t := by
  let u := fun s => C.rotate s *ᵥ x
  have k := hasDerivAt_pi.mp (C.derivative x t)
  have e : -C.along t (C.parallelFrame x t) = C.localFrame (rest (C.turn (u t))) := by
    rw [parallelFrame,C.along_local]
    funext i
    fin_cases i <;> simp [u,rest,turn,localFrame,staticFrame,Observer.boost,neg_div]
  rw [e]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [parallelFrame,localFrame,staticFrame,Observer.boost,rest,u]
  · exact ((k 2).const_mul C.rider.w).div_const C.lapse
  · exact (k 0).const_mul C.lapse
  · exact (k 1).div_const C.r
  · exact ((k 2).const_mul C.rider.g).div_const C.r

end
end Theory.EventGeometry.Orbital.Circle
