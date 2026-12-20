import math.BMNFourMatch

/-!
# The shortest ring where the asymptotic four-loop interaction fits
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop
variable {u : Line 3}

def pattern5 : Line 3 := fun i => if i.val = 0 ∨ i.val = 3 then 1 else -1

def energy5 (β t : ℝ) := 8*t - 24*t^2 + 136*t^3 - (920+32*β)*t^4

theorem pattern_even : EvenLine pattern5 := by
  intro p hp
  rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]
  simp only [pattern5,show 3-p=0 ↔ p=3 by omega,show 3-p=3 ↔ p=0 by omega,or_comm]

theorem five_first (hu : EvenLine u) : first 3 *ᵥ u = (4*(u 0-u 1)) • pattern5 := by
  have e : u 3 = u 0 := hu 0 (by decide)
  have f : u 2 = u 1 := hu 1 (by decide)
  funext i
  simp only [first,smul_mulVec,Pi.smul_apply,smul_eq_mul,jump_apply]
  fin_cases i <;> norm_num [backward,forward,read,pattern5] <;>
    simp [show (⟨3,by decide⟩ : Gap 3) = 3 from rfl,
      show (⟨2,by decide⟩ : Gap 3) = 2 from rfl,e,f] <;> ring

theorem five_mode : first 3 *ᵥ pattern5 = (8:ℝ) • pattern5 := by
  rw [five_first pattern_even,show pattern5 0 = 1 from rfl,show pattern5 1 = -1 from rfl]
  norm_num

theorem five_second (hu : EvenLine u) : second 3 *ᵥ u = (-12*(u 0-u 1)) • pattern5 := by
  have a : first 3 *ᵥ edge 3 = (4:ℝ) • pattern5 := by
    rw [five_first (edge_even 3)]
    norm_num [edge]
  rw [contact,boundary_even (first_even hu),five_first hu,mulVec_smul,five_mode,
    read_scale,mulVec_smul,a,show read pattern5 0 = 1 from rfl]
  module

theorem five_walls : wall 3 1 = pattern5 ∧ wall 3 2 = pattern5 ∧ wall 3 3 = 0 := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [wall,ends,flag,pattern5]

theorem five_dot (hu : EvenLine u) : pattern5 ⬝ᵥ u = 2*(u 0-u 1) := by
  rw [← five_walls.1,wall_dot hu (by decide : 1 ≤ 3)]
  rfl

theorem five_third (hu : EvenLine u) : third 3 *ᵥ u = (68*(u 0-u 1)) • pattern5 := by
  simp only [third,cube,add_mulVec,smul_mulVec,← mulVec_mulVec,five_first hu,
    mulVec_smul,five_mode,outer_apply,five_walls.1,five_walls.2.1,five_dot hu]
  module

theorem five_fourth (hu : EvenLine u) (β δ : ℝ) :
    operator 3 β δ *ᵥ u = (-(460+16*β)*(u 0-u 1)) • pattern5 := by
  simp only [operator,fourthPower,contacts,add_mulVec,sub_mulVec,smul_mulVec,← mulVec_mulVec,
    five_first hu,mulVec_smul,five_mode,pair_apply,five_walls.1,five_walls.2.1,five_walls.2.2,
    zero_dotProduct,zero_smul,smul_zero,five_dot hu]
  module

theorem five_action (hu : EvenLine u) (β δ t : ℝ) :
    (model 3 β δ).total t *ᵥ u = (energy5 β t/2*(u 0-u 1)) • pattern5 := by
  rw [Model.total,smul_mulVec,unpack,five_first hu,five_second hu,five_third hu,
    five_fourth hu,energy5]
  module

end
end Theory.PlaneWave.FourLoop
