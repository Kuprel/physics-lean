import math.BMNContact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Standing waves and their endpoint residual
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ}

def standing (J : ℕ) (θ : ℝ) : Line J :=
  fun i => cos ((2*(i.val:ℝ) - J)*θ)

def eigen (θ : ℝ) := 16*sin θ^2
def mismatch (J : ℕ) (θ : ℝ) := -8*sin ((J+1:ℝ)*θ)*sin θ

theorem standing_read (θ : ℝ) {p : ℕ} (hp : p ≤ J) :
    read (standing J θ) p = cos ((2*(p:ℝ) - J)*θ) := by
  rw [read_at _ hp]
  rfl

theorem standing_even (J : ℕ) (θ : ℝ) : EvenLine (standing J θ) := by
  intro p hp
  rw [standing_read θ (Nat.sub_le J p),standing_read θ hp,Nat.cast_sub hp,
    show (2*((J:ℝ)-p)-J)*θ = -((2*p-J:ℝ)*θ) by ring,cos_neg]

theorem dispersion_line (x θ : ℝ) :
    4*((cos x - cos (x-2*θ))+(cos x - cos (x+2*θ))) = eigen θ * cos x := by
  rw [cos_sub,cos_add,cos_two_mul_eq_one_sub,eigen]
  ring

theorem gap_trig (J : ℕ) (θ : ℝ) :
    4*(cos (((J:ℝ)+2)*θ) - cos ((J:ℝ)*θ)) = mismatch J θ := by
  have e : ((J:ℝ)+2)*θ = ((J:ℝ)+1)*θ+θ := by ring
  have f : (J:ℝ)*θ = ((J:ℝ)+1)*θ-θ := by ring
  rw [e,f,cos_add,cos_sub,mismatch]
  ring

theorem back_wave (θ : ℝ) {p : ℕ} (hp : p ≤ J) :
    4*backward 1 (standing J θ) p =
      4*(cos ((2*(p:ℝ)-J)*θ) - cos ((2*(p:ℝ)-J)*θ-2*θ)) +
      (if p = 0 then mismatch J θ else 0) := by
  unfold backward
  by_cases h : p = 0
  · subst p
    rw [ite_eq_right (by decide),ite_eq_left rfl,Nat.cast_zero,mul_zero,mul_zero,zero_sub,neg_mul,
      show -((J:ℝ)*θ)-2*θ = -(((J:ℝ)+2)*θ) by ring,cos_neg,cos_neg,← gap_trig]
    ring
  rw [ite_eq_left (by omega),ite_eq_right h,standing_read _ hp,standing_read _ (by omega),
    Nat.cast_sub (by omega),Nat.cast_one,add_zero]
  congr 3
  ring

theorem forward_wave (θ : ℝ) {p : ℕ} (hp : p ≤ J) :
    4*forward 1 (standing J θ) p =
      4*(cos ((2*(p:ℝ)-J)*θ) - cos ((2*(p:ℝ)-J)*θ+2*θ)) +
      (if p = J then mismatch J θ else 0) := by
  rw [← (standing_even J θ).flip _ hp,back_wave θ (Nat.sub_le J p),Nat.cast_sub hp,
    show (2*((J:ℝ)-p)-J)*θ = -((2*p-J:ℝ)*θ) by ring,cos_neg,
    show -((2*p-J:ℝ)*θ)-2*θ = -((2*p-J:ℝ)*θ+2*θ) by ring,cos_neg]
  simp only [show J-p = 0 ↔ p = J by omega]

theorem residual (hJ : 2 ≤ J) (θ : ℝ) :
    first J *ᵥ standing J θ = eigen θ • standing J θ + mismatch J θ • edge J := by
  funext i
  have hp := Nat.le_of_lt_succ i.isLt
  rw [first,smul_mulVec,Pi.smul_apply,smul_eq_mul,jump_apply,mul_add,
    back_wave _ hp,forward_wave _ hp,add_add_add_comm,← mul_add,dispersion_line]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,standing,edge]
  split_ifs <;> first | omega | ring

end
end Theory.PlaneWave
