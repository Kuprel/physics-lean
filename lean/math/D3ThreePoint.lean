import math.D3ColumnStep
import math.D3Minors

/-!
# A finite-rank matrix three-point function

Multiply a projected minor by a centered power trace. The overlap
with the larger projected minor is a signed transition amplitude
times the squared norm of the smaller state.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator
open scoped InnerProductSpace
variable {N k q : ℕ} [NeZero N]

theorem physical_image (h : k ≤ N) :
    identify N (physical N k h) = columnOperator N k h := by
  apply matrix_injective
  rw [← unitary_image]
  change transform N _ = boundary N k h
  rw [← image_column]
  apply congrArg (transform N)
  exact Subtype.ext (physical_signal h)

def withTrace (q : ℕ) (f : singlets N) : singlets N :=
  ⟨matrixPower N q * f.val,(singlets N).mul_mem (power_mem q) f.property⟩

theorem withTrace_image (q : ℕ) (x : constrained N) :
    identify N ⟨create N q x.val,create_preserves q x.property⟩ =
      withTrace q (identify N x) := by
  apply (correspondence N).injective
  apply Subtype.ext
  rw [correspondence_apply,diagonal,correspondence_apply]
  change expand N (create N q x.val) = radial (matrixPower N q * (identify N x).val)
  rw [create_formula,radial_mul,restrict_power,diagonal]

theorem withTrace_pair (q : ℕ) (x y : constrained N) :
    ⟪matrixVector N (withTrace q (identify N x)),matrixVector N (identify N y)⟫_ℂ =
      ⟪signal N x.val,signal N (annihilate N q y.val)⟫_ℂ := by
  rw [← withTrace_image,← unitary_image,← unitary_image,LinearIsometryEquiv.inner_map_map]
  exact reverse_jump _ _ _

def insertion (N k q : ℕ) [NeZero N] (h : k ≤ N) :=
  matrixVector N (withTrace q (columnOperator N k h))

theorem three_point (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    ⟪insertion N (k-q) q (by omega),boundary N k h⟫_ℂ =
      amplitude N k q * (‖boundary N (k-q) (by omega)‖:ℂ)^2 := by
  have e : ‖boundary N (k-q) (by omega)‖ =
      ‖signal N (physical N (k-q) (by omega)).val‖ := by
    rw [boundary,← physical_image,← unitary_image,LinearIsometryEquiv.norm_map]
    rfl
  rw [e,insertion,boundary,← physical_image,← physical_image,withTrace_pair,transition h d u,
    map_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  rfl

theorem signed_three_point (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    ⟪insertion N (k-q) q (by omega),boundary N k h⟫_ℂ =
      -(-1:ℂ)^q * (dressing N q:ℂ) * retained N (k-q) * N.descFactorial k := by
  rw [three_point h d u,← Complex.ofReal_pow,boundary_norm,Complex.ofReal_mul,
    Complex.ofReal_natCast,amplitude,← split_weight h d,Nat.cast_mul]
  ring

end
end Theory.Giant.Sea
