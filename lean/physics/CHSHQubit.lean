import math.CHSHQubit
import physics.CHSHAnticommutator

/-!
# A single qubit extraction isometry and its measurement errors
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H K : Type*}

variable [NormedAddCommGroup H] [NormedAddCommGroup K]

variable [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]

def half : ℂ := 1/2

theorem half_norm : ‖half‖ = (1:ℝ)/2 := by simp [half]

def swap (A : Side H) : H →ₗᵢ[ℂ] Bit H where
  toFun v := pair (half • (v+A.Z v)) (half • A.X (v-A.Z v))
  map_add' v w := by apply ext <;> simp <;> module
  map_smul' d v := by apply ext <;> simp <;> module
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pair (half • (v+A.Z v)) (half • A.X (v-A.Z v))‖^2 = _
    rw [sq_pair,norm_smul,norm_smul,A.X.norm_map,mul_pow,mul_pow,norm_add_sq (𝕜 := ℂ),
      norm_sub_sq (𝕜 := ℂ),half_norm,A.Z.norm_map]
    ring

theorem swap_apply (A : Side H) (v : H) :
    swap A v = pair (half • (v+A.Z v)) (half • A.X (v-A.Z v)) := rfl

theorem swap_z (A : Side H) (v : H) : swap A (A.Z v) = zGate (swap A v) := by
  apply ext <;> simp [swap_apply,z_apply,A.zz] <;> module

theorem swap_x (A : Side H) (v : H) :
    ‖swap A (A.X v) - xGate (swap A v)‖ ≤ ‖anti A v‖ := by
  have e : swap A (A.X v) - xGate (swap A v) =
      pair (half • anti A v) (-half • A.X (anti A v)) := by
    apply ext <;> simp [swap_apply,x_apply,anti,A.xx] <;> module
  rw [e]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_pair,norm_smul,norm_smul,norm_neg,half_norm,A.X.norm_map]
  nlinarith [sq_nonneg ‖anti A v‖]

end
end Theory.Rigidity
