import math.BMNThreeSide

/-!
# Three-site jumps across the second marked letter
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

variable {J p : ℕ} {u : Line J}

theorem crossing (hJ : 2 ≤ J) (hu : EvenLine u) (hp : p ≤ J) :
    changeAt (cyclic u) (spanGap J p) (spanGap J 2) =
      backward 3 u p + (flag 0 p - flag 1 p)*(read u 0 - read u 1) := by
  rw [changeAt,at_span u hp]
  have eq : spanGap J p = spanGap J 2 ↔ p = 2 := by
    constructor
    · intro h
      have v := congrArg ZMod.val h
      rw [span_val hp,span_val hJ] at v
      omega
    rintro rfl
    rfl
  simp only [eq,backward,flag]
  by_cases a : 3 ≤ p
  · have e : spanGap J p - spanGap J 2 = spanGap J (p-3) := by
      apply ZMod.val_injective
      rw [ZMod.val_sub (by rw [span_val hp,span_val hJ]; omega),span_val hJ,span_val hp,
        span_val (by omega)]
      omega
    simp [e,at_span u (by omega : p-3 ≤ J),a,show p ≠ 2 by omega,
      show 0 ≠ p by omega,show 1 ≠ p by omega]
  have v : p=0 ∨ p=1 ∨ p=2 := by omega
  rcases v with rfl|rfl|rfl
  · have k : spanGap J 0-spanGap J 2 = -spanGap J 1 := by norm_num [spanGap]
    simp [k,hu.cyclic_neg,at_span u (by omega : 1 ≤ J)]
  · have k : spanGap J 1-spanGap J 2 = -spanGap J 0 := by norm_num [spanGap]
    simp [k,hu.cyclic_neg,at_span u (Nat.zero_le _)]
  simp

def mirror (p d : ℕ) := if d ≤ p then p-d else d-p-1
def reflected (d : ℕ) (u : Line J) (p : ℕ) := read u p - read u (mirror p d)
def bulk (u : Line J) (p : ℕ) := 120*reflected 1 u p - 48*reflected 2 u p + 8*reflected 3 u p

def atWall (d : ℕ) (u : Line J) (p : ℕ) :=
  (flag 0 p - flag d p)*(read u 0-read u d)

theorem side_eq (hJ : 2 ≤ J) (hu : EvenLine u) (hp : p ≤ J) :
    side u p = bulk u p + 40 * atWall 1 u p - 4 * atWall 2 u p := by
  rw [side,crossing hJ hu hp,show spanGap J 0 = ((1:ℕ):Site J) from rfl,
    show spanGap J 1 = ((2:ℕ):Site J) from rfl,backward_change hJ hu (by decide) hp,
    backward_change hJ hu (by decide) hp]
  unfold overlap bulk reflected mirror backward atWall flag
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ 3 ≤ p by omega) with rfl|rfl|rfl|h
  · norm_num; ring
  · norm_num; ring
  · norm_num; ring
  simp only [ite_eq_left h,ite_eq_left (by omega : 2 ≤ p),ite_eq_left (by omega : 1 ≤ p),
    ite_eq_right (by omega : 0 ≠ p),ite_eq_right (by omega : 1 ≠ p),ite_eq_right (by omega : 2 ≠ p)]
  ring

end
end Theory.PlaneWave.ThreeLoop
