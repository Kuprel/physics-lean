import math.EventSphericalTides
import math.EventOneClock

/-!
# From spherical curvature to a freely carried laboratory

The radial and tangential directions turn at rate √a. Transporting
them gives the rotating tidal history in the Jacobi equation.
-/

namespace Theory.EventGeometry.Spherical.Site
noncomputable section
open Real Matrix Orbital JacobiEvolution JacobiEvolution.Coupled Raychaudhuri Full
open scoped Matrix.Norms.Operator

variable (S : Site)

def rotate (t : ℝ) : Mat :=
  !![cos (S.spin*t),0,sin (S.spin*t);
    0,1,0;
    -sin (S.spin*t),0,cos (S.spin*t)]

theorem rotate_zero : S.rotate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate]

theorem orthogonal (t : ℝ) : S.rotate t * (S.rotate t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate,Matrix.mul_apply,
    Fin.sum_univ_succ] <;> nlinarith [sin_sq_add_cos_sq (S.spin*t)]

def turn (x : Axis) : Axis := ![S.spin*x 2,0,-S.spin*x 0]

theorem derivative (x : Axis) (t : ℝ) :
    HasDerivAt (fun s => S.rotate s *ᵥ x) (S.turn (S.rotate t *ᵥ x)) t := by
  have k : HasDerivAt (fun s => S.spin*s) S.spin t := by
    simpa using (hasDerivAt_id' t).const_mul S.spin
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [turn,rotate,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · apply ((k.cos.mul_const (x 0)).add (k.sin.mul_const (x 2))).congr_deriv
    ring
  · exact hasDerivAt_const _ _
  · apply ((k.sin.mul_const (x 0)).neg.add (k.cos.mul_const (x 2))).congr_deriv
    ring

def parallelFrame (x : Axis) (t : ℝ) := S.localFrame (rest (S.rotate t *ᵥ x))

theorem frame_metric (x y : Axis) (t : ℝ) :
    S.lower (S.parallelFrame x t) ⬝ᵥ S.parallelFrame y t = x ⬝ᵥ y := by
  have a (p q : Axis) : eta (rest p) (rest q) = p ⬝ᵥ q := by
    simp [eta,rest,dotProduct,Fin.sum_univ_succ]
    ring
  unfold parallelFrame localFrame
  rw [S.static_isometry,Observer.isometry,a,← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (S.orthogonal t),Matrix.one_mulVec]

theorem frame_orthogonal (x : Axis) (t : ℝ) :
    S.lower (S.parallelFrame x t) ⬝ᵥ S.velocityVector = 0 := by
  unfold parallelFrame velocityVector localFrame
  rw [S.static_isometry,Observer.isometry]
  simp [rest,eta]

theorem parallel (x : Axis) (t : ℝ) :
    HasDerivAt (S.parallelFrame x) (-S.along (S.parallelFrame x t)) t := by
  let u := fun s => S.rotate s *ᵥ x
  have k := hasDerivAt_pi.mp (S.derivative x t)
  have e : -S.along (S.parallelFrame x t) = S.localFrame (rest (S.turn (u t))) := by
    rw [parallelFrame,S.along_local]
    funext i
    fin_cases i <;> simp [u,rest,turn,localFrame,staticFrame,Observer.boost,neg_div]
  rw [e]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [parallelFrame,localFrame,staticFrame,Observer.boost,rest,u]
  · exact ((k 2).const_mul S.rider.w).div_const S.lapse
  · exact (k 0).const_mul S.lapse
  · exact (k 1).div_const S.r
  · exact ((k 2).const_mul S.rider.g).div_const S.r

variable (Q : Mat)

def matrix (t : ℝ) : Mat :=
  (S.rotate t * Q)ᵀ * S.tides * (S.rotate t * Q)

theorem isCurvature (t : ℝ) (x : Axis) :
    x ⬝ᵥ S.matrix Q t *ᵥ x =
    S.contraction (S.parallelFrame (Q *ᵥ x) t) S.velocityVector := by
  change _ = S.tide (S.rider.boost (rest (S.rotate t *ᵥ Q *ᵥ x)))
    (S.rider.boost ![1,0,0,0])
  rw [S.boosted,Matrix.mulVec_mulVec]
  unfold matrix
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem continuous_rotate : Continuous S.rotate := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotate] <;> fun_prop

theorem continuous_matrix_path : Continuous (S.matrix Q) := by
  have e := S.continuous_rotate
  unfold matrix
  fun_prop

theorem symmetric (t : ℝ) : (S.matrix Q t).IsSymm := by
  have e : (S.tides)ᵀ = S.tides := Matrix.isSymm_diagonal _
  unfold Matrix.IsSymm matrix
  simp only [transpose_mul,transpose_transpose,e,Matrix.mul_assoc]

def experiment : Tidal 3 := ⟨S.matrix Q,S.continuous_matrix_path Q,S.symmetric Q⟩

def rotation := Qᵀ * S.generator * Q

theorem skew : S.generatorᵀ = -S.generator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator]

theorem rotation_skew : (S.rotation Q)ᵀ = - S.rotation Q := by
  rw [rotation,transpose_mul,transpose_mul,S.skew,transpose_transpose,neg_mul,mul_neg,
    Matrix.mul_assoc]

theorem rotate_rate (t : ℝ) :
    HasDerivAt S.rotate (S.rotate t * S.generator) t := by
  have k : HasDerivAt (fun s => S.spin*s) S.spin t := by
    simpa using (hasDerivAt_id' t).const_mul S.spin
  have a := k.cos
  have b := k.sin
  have c := k.sin.neg
  simp only [Pi.neg_def,neg_mul] at a b c
  apply (hasDerivAt_matrix_iff _ _ _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotate,generator,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first | exact a | exact b | exact c | exact hasDerivAt_const _ _

theorem rotated_rate (o : Q * Qᵀ = 1) (t : ℝ) :
    HasDerivAt (fun u => S.rotate u * Q) (S.rotate t * Q * S.rotation Q) t := by
  apply (hasDerivAt_mul (S.rotate_rate t) (hasDerivAt_const t Q)).congr_deriv
  rw [mul_zero,add_zero,rotation,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (S.rotate t) Q,o,mul_one]

theorem rotating (o : Q * Qᵀ = 1) : Rotating (S.experiment Q) (S.rotation Q) := by
  intro t
  have h := S.rotated_rate Q o t
  have a := hasDerivAt_mul (Holography.hasDerivAt_transpose h)
    (hasDerivAt_const t (S.tides))
  apply (hasDerivAt_mul a h).congr_deriv
  rw [transpose_mul _ (S.rotation Q),S.rotation_skew]
  change _ = S.matrix Q t * _ - _ * S.matrix Q t
  unfold matrix
  noncomm_ring

end
end Theory.EventGeometry.Spherical.Site
