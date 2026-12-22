import math.CHSHSinglet
import math.CHSHTensor

/-!
# Robust CHSH certification and its zero-deficit specialization
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Side H} {v : H} {δ : ℝ}

def bound (δ : ℝ) : ℝ := 22 * error δ

theorem bound_zero : bound 0 = 0 := by simp [bound,error]

theorem vanishing : Tendsto bound (𝓝 0) (𝓝 0) := by
  have h : Continuous bound := by unfold bound error; fun_prop
  simpa only [bound_zero] using (h.tendsto (0:ℝ))

theorem measured {x w y : Bits H} {ε : ℝ} (T : Bits H →ₗᵢ[ℂ] Bits H)
    (h₁ : ‖x - T w‖ ≤ 6 * error ε) (h₂ : ‖w-y‖ ≤ 16 * error ε) :
    ‖x - T y‖ ≤ bound ε := by
  apply (triangle x (T w) (T y)).trans
  rw [← map_sub,LinearIsometry.norm_map,bound]
  linarith only [h₁,h₂]

def flipSigns (B : Side H) : Side H where
  Z := { toFun := fun u => -B.Z u
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp
         norm_map' := by intros; simp }
  X := { toFun := fun u => -B.X u
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp
         norm_map' := by intros; simp }
  zz u := by change -B.Z (-B.Z u) = u; simp [B.zz]
  xx u := by change -B.X (-B.X u) = u; simp [B.xx]

theorem reverse_score (A B : Side H) (v : H) :
    score A (flipSigns B) v = -score A B v := by
  simp [score,flipSigns]
  ring

theorem Separated.flip (h : Separated A B) : Separated A (flipSigns B) := by
  constructor <;> intro u <;> simp [flipSigns,h.zz,h.zx,h.xz,h.xx]

end
end Theory.Rigidity
