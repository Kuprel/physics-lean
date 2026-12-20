import math.TraceExclusion
import math.SingletDynamics

/-!
# Finite-rank two-point functions in time

Excitation energy counts degree above the determinant. On the matrix
side a trace has charge p even after orthogonalizing against products.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open QuantumField CompletedFock MvPolynomial
open scoped InnerProductSpace
variable {n p : ℕ}

theorem particle_grade (q : relative n) (hq : q.val.IsHomogeneous (p + ground n)) (t : ℝ) :
    (particleFlow n).U t (particleVector n q) =
      phase (-t * p) • particleVector n q := by
  apply Subtype.ext
  change (evolution (Fin n) (ground n)).U t (unitFactor n • embed q.val) =
    phase (-t * p) • unitFactor n • embed q.val
  rw [map_smul,evolution_embed,dilate_homogeneous _ hq,map_smul,phase_pow,
    smul_smul (phase _),← phase_add,Nat.cast_add,
    show t * ground n + -t * ((p:ℝ) + ground n) = -t * p by ring,smul_comm]

theorem wave_time (h : 1 < p) (hp : p ≤ n) (t : ℝ) :
    (particleFlow n).U t (wave h hp) = phase (-t * p) • wave h hp := by
  unfold wave
  apply particle_grade
  change (normalized n p).IsHomogeneous _
  rw [normalized,smul_eq_C_mul]
  exact (dual_grade _ _).C_mul _

variable [NeZero n]

theorem single_time (h : 1 < p) (t : ℝ) :
    (matrixFlow n).U t (single n p) = phase (-t * p) • single n p := by
  rcases le_or_gt p n with hp | hp
  · apply (unitary n).injective
    rw [time,map_smul,single_image h hp,wave_time h hp]
  rw [single_above hp,map_zero,smul_zero]

theorem single_correlation (h : 1 < p) (t : ℝ) :
    ⟪single n p,(matrixFlow n).U t (single n p)⟫_ℂ = phase (-t * p) * twoPoint n p := by
  rw [single_time h,inner_smul_right,← single_norm n h,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow]
  rfl

end
end Theory.MatrixOscillator.Slater
