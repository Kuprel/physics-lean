import math.BMNThreeBulk

/-!
# The two contact terms as symmetric rank-one operators
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix Finset
variable {J k p : ℕ} {u : Line J}

def ends (J k : ℕ) : Line J := fun i => flag k i.val + flag k (J-i.val)
def wall (J k : ℕ) := ends J 0 - ends J k
def outer (J k : ℕ) := vecMulVec (wall J k) (wall J k)

theorem ends_read (k : ℕ) (hp : p ≤ J) :
    read (ends J k) p = flag k p + flag k (J-p) := by rw [read_at _ hp]; rfl

theorem ends_dot (hu : EvenLine u) (hk : k ≤ J) :
    ends J k ⬝ᵥ u = 2 * read u k := by
  have a (i : Gap J) : flag k (J-i.val) = flag (J-k) i.val := by
    have := i.isLt
    simp only [flag,show k = J-i.val ↔ J-k = i.val by omega]
  simp only [dotProduct,ends,a,add_mul,sum_add_distrib]
  simp only [flag,read_sum,hu k hk,two_mul]

theorem wall_dot (hu : EvenLine u) (hk : k ≤ J) :
    wall J k ⬝ᵥ u = 2*(read u 0-read u k) := by
  rw [wall,sub_dotProduct,ends_dot hu (Nat.zero_le _),ends_dot hu hk,mul_sub]

theorem outer_apply (u : Line J) (k : ℕ) :
    outer J k *ᵥ u = (wall J k ⬝ᵥ u) • wall J k := by
  rw [outer,vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

theorem outer_read (hu : EvenLine u) (hp : p ≤ J) (hk : k ≤ J) :
    read (outer J k *ᵥ u) p = 2*(atWall k u p + atWall k u (J-p)) := by
  rw [outer_apply,read_scale,wall_dot hu hk,wall,read_sub,ends_read _ hp,ends_read _ hp]
  unfold atWall
  ring

theorem outer_symmetric (J k : ℕ) : (outer J k).IsHermitian := by
  unfold IsHermitian outer
  rw [conjTranspose_vecMulVec,star_trivial]

theorem wall_even (J k : ℕ) : EvenLine (wall J k) := by
  intro p hp
  simp only [wall,read_sub,ends_read _ hp,ends_read _ (Nat.sub_le J p),Nat.sub_sub_self hp]
  ring

def third (J : ℕ) := cube J + (20:ℝ) • outer J 1 + (-2:ℝ) • outer J 2

theorem third_symmetric (J : ℕ) : (third J).IsHermitian := by
  have a : (first J).IsHermitian := (jump_symmetric J 1).smul (star_trivial _)
  have b : (cube J).IsHermitian := by
    rw [cube,← sq,← pow_succ']
    exact (a.pow 3).smul (star_trivial _)
  exact (b.add ((outer_symmetric _ _).smul (star_trivial _))).add
    ((outer_symmetric _ _).smul (star_trivial _))

theorem first_even (hu : EvenLine u) : EvenLine (first J *ᵥ u) := by
  rw [first,smul_mulVec]
  exact (hu.jump 1).smul _

theorem third_even (hu : EvenLine u) : EvenLine (third J *ᵥ u) := by
  simp only [third,cube,add_mulVec,smul_mulVec,← mulVec_mulVec,outer_apply]
  exact (((first_even (first_even (first_even hu))).smul _).add
    (((wall_even J 1).smul _).smul _)).add (((wall_even J 2).smul _).smul _)

theorem third_action (hJ : 2 ≤ J) (hu : EvenLine u) (x y : Site J) (h : x ≠ y) :
    sweep 1 (word u) x y = word (third J *ᵥ u) x y := by
  obtain ⟨p,hp,q⟩ := gap_exists (sub_ne_zero.mpr (Ne.symm h))
  rw [sides hJ hu hp q,side_eq hJ hu hp,side_eq hJ hu (Nat.sub_le J p),
    word,translate,q,at_span _ hp,third,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,
    read_add,read_add,read_scale,read_scale,outer_read hu hp (by omega : 1 ≤ J),
    outer_read hu hp hJ,← bulk_action hJ hu hp]
  ring

end
end Theory.PlaneWave.ThreeLoop
