import math.BMNThreeChain

/-!
# Action of the nearest-neighbor operator at the contact sites
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Real
variable {J : ℕ} {u : Line J}

theorem paired (u v : Line J) :
    u ⬝ᵥ first J *ᵥ v = (first J *ᵥ u) ⬝ᵥ v := by
  have r : (first J)ᵀ = first J := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ((jump_symmetric J 1).smul (star_trivial (4:ℝ))).eq
  rw [dotProduct_mulVec,← mulVec_transpose,r]

theorem edge_ends (hJ : 2 ≤ J) : edge J = ends J 0 := by
  funext i
  have := i.isLt
  simp only [edge,ends,flag]
  split_ifs <;> norm_num <;> omega

theorem edge_dot (hJ : 2 ≤ J) (hu : EvenLine u) :
    edge J ⬝ᵥ u = 2 * read u 0 := by rw [edge_ends hJ,ends_dot hu (Nat.zero_le _)]

theorem first_zero (hJ : 2 ≤ J) (u : Line J) :
    read (first J *ᵥ u) 0 = 4*(read u 0-read u 1) := by
  rw [first,smul_mulVec,read_scale,read_jump _ _ (Nat.zero_le _)]
  simp [backward,forward,show 1 ≤ J by omega]

theorem first_one (hJ : 2 ≤ J) (u : Line J) :
    read (first J *ᵥ u) 1 = 4*(2*read u 1-read u 0-read u 2) := by
  rw [first,smul_mulVec,read_scale,read_jump _ _ (by omega : 1 ≤ J)]
  norm_num [backward,forward,hJ]
  ring

theorem first_edge (hJ : 2 ≤ J) : first J *ᵥ edge J = (4:ℝ) • wall J 1 := by
  apply FullTrace.project_injective hJ (first_even (edge_even J)) ((wall_even _ _).smul _)
  funext i
  have hi := Comparison.mode_even J i.val
  simp only [FullTrace.project]
  rw [paired,dotProduct_comm,edge_dot hJ (first_even hi),first_zero hJ,dotProduct_smul,
    dotProduct_comm,wall_dot hi (by omega : 1 ≤ J),smul_eq_mul]
  ring

theorem first_wall (hJ : 2 ≤ J) :
    first J *ᵥ wall J 1 = (12:ℝ) • wall J 1 + (-4:ℝ) • wall J 2 := by
  apply FullTrace.project_injective hJ (first_even (wall_even _ _))
    (((wall_even _ _).smul _).add ((wall_even _ _).smul _))
  funext i
  have hi := Comparison.mode_even J i.val
  simp only [FullTrace.project]
  rw [paired,dotProduct_comm,wall_dot (first_even hi) (by omega : 1 ≤ J),
    first_zero hJ,first_one hJ,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_comm,wall_dot hi (by omega : 1 ≤ J),dotProduct_comm,wall_dot hi hJ]
  simp only [smul_eq_mul]
  ring

theorem wall_one (hJ : 2 ≤ J) : wall J 1 = (1/4:ℝ) • (first J *ᵥ edge J) := by
  rw [first_edge hJ]
  module

theorem wall_two (hJ : 2 ≤ J) :
    wall J 2 = (3/4:ℝ) • (first J *ᵥ edge J) +
      (-1/16:ℝ) • (first J *ᵥ (first J *ᵥ edge J)) := by
  rw [first_edge hJ,mulVec_smul,first_wall hJ]
  module

end
end Theory.PlaneWave.ThreeLoop
