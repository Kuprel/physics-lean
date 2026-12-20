import math.BMNThreeChain
import math.BMNExample

/-!
# The spectrum of the four-letter word from the swap rule alone
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix
variable {u : Line 2}

def pattern4 : Line 2 := fun i => if i.val = 1 then -2 else 1
def energy4 (t : ℝ) := 12*t-48*t^2+336*t^3

theorem four_first (hu : EvenLine u) :
    first 2 *ᵥ u = (4*(u 0-u 1)) • pattern4 := by
  have e : u 2 = u 0 := hu 0 (by decide)
  funext i
  simp only [first,smul_mulVec,Pi.smul_apply,smul_eq_mul,jump_apply]
  fin_cases i <;> norm_num [backward,forward,read,pattern4] <;>
    simp [show (⟨2,by decide⟩ : Gap 2) = 2 from rfl,e]
  ring

theorem pattern_even : EvenLine pattern4 := by
  intro p hp
  rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
  simp only [pattern4,show 2-p = 1 ↔ p = 1 by omega]

theorem four_third (hu : EvenLine u) :
    third 2 *ᵥ u = (112*(u 0-u 1)) • pattern4 := by
  have z : first 2 *ᵥ pattern4 = (12:ℝ) • pattern4 := by
    rw [four_first pattern_even,show pattern4 0 = 1 from rfl,show pattern4 1 = -2 from rfl]
    norm_num
  have w : wall 2 1 = pattern4 := by
    funext i
    fin_cases i <;> norm_num [wall,ends,flag,pattern4]
  have a : read u 2 = read u 0 := hu 0 (by decide)
  rw [third,cube,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec,four_first hu,mulVec_smul,z,mulVec_smul,
    mulVec_smul,z,outer_apply,outer_apply,wall_dot hu (by decide : 1 ≤ 2),
    wall_dot hu le_rfl,w,a,sub_self,show read u 0 = u 0 from rfl,show read u 1 = u 1 from rfl]
  module

theorem action_four (hu : EvenLine u) (t : ℝ) :
    matrix 2 t *ᵥ u = (energy4 t/3 * (u 0-u 1)) • pattern4 := by
  rw [matrix,add_mulVec,smul_mulVec,four_third hu,four_rows hu]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pattern4,energy4]
  ring

theorem four_spectrum (t b : ℝ) : Spectrum 2 t b ↔ b = 0 ∨ b = energy4 t := by
  rw [spectrum_iff (by decide)]
  constructor
  · rintro ⟨u,nu,hu,e⟩
    by_cases z : b = 0
    · exact Or.inl z
    right
    rw [action_four hu] at e
    have k : u 0-u 1 ≠ 0 := by
      intro q
      rw [q,mul_zero,zero_smul] at e
      exact nu ((smul_eq_zero.mp e.symm).resolve_left z)
    have a := congrFun e 0
    have c := congrFun e 1
    simp [pattern4] at a c
    apply mul_right_cancel₀ k
    linear_combination c-a
  rintro (rfl|rfl)
  · have h : EvenLine (fun _ : Gap 2 => 1) := by
      intro p hp
      rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
    exact ⟨_,fun z => one_ne_zero (congrFun z 0),h,by rw [action_four h]; simp⟩
  refine ⟨pattern4,fun z => one_ne_zero (congrFun z 0),pattern_even,?_⟩
  rw [action_four pattern_even,show pattern4 0 = 1 from rfl,show pattern4 1 = -2 from rfl]
  module

end
end Theory.PlaneWave.ThreeLoop
