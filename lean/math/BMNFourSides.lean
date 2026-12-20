import math.BMNFourSweep
import math.BMNThreeCross

/-!
# Oriented jumps and collisions at each separation
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop
variable {J p : ℕ} {u : Line J}

def side (β δ : ℝ) (u : Line J) (p : ℕ) :=
  -1120*changeAt (cyclic u) (spanGap J p) (spanGap J 0) +
    560*changeAt (cyclic u) (spanGap J p) (spanGap J 1) -
    160*changeAt (cyclic u) (spanGap J p) (spanGap J 2) +
    20*changeAt (cyclic u) (spanGap J p) (spanGap J 3) +
    FourLoop.correction β δ (read u 0) (read u 1) (read u 2) (read u 3)
      (flag 0 p) (flag 1 p) (flag 2 p) (flag 3 p)

theorem sides (hJ : 3 ≤ J) (hu : EvenLine u) (hp : p ≤ J) (β δ : ℝ)
    {x y : Site J} (q : y-x = spanGap J p) :
    circuit β δ 1 (word u) x y = side β δ u p + side β δ u (J-p) := by
  have t : x ≠ y := fun e => span_ne hp (q.symm.trans (sub_eq_zero.mpr e.symm))
  have a : (1:Site J) = spanGap J 0 := by simp [spanGap]
  have b : (1:Site J)+1 = spanGap J 1 := by norm_num [spanGap]
  have c : (1:Site J)+1+1 = spanGap J 2 := by norm_num [spanGap]
  have d : (1:Site J)+1+1+1 = spanGap J 3 := by norm_num [spanGap]
  have n₁ := a.trans_ne (span_ne (Nat.zero_le J))
  have n₂ := b.trans_ne (span_ne (by omega : 1 ≤ J))
  have n₃ := c.trans_ne (span_ne (by omega : 2 ≤ J))
  have n₄ := d.trans_ne (span_ne hJ)
  rw [word,circuit_eq β δ n₁ n₂ n₃ n₄ t hu.cyclic_neg,hop_formula n₁ hu.cyclic_neg t,
    hop_formula n₂ hu.cyclic_neg t,hop_formula n₃ hu.cyclic_neg t,hop_formula n₄ hu.cyclic_neg t,
    q,d,c,b,a,marked hp hJ,marked hp (by omega : 2 ≤ J),marked hp (by omega : 1 ≤ J),
    marked hp (Nat.zero_le _),at_span u hJ,at_span u (by omega : 2 ≤ J),
    at_span u (by omega : 1 ≤ J),at_span u (Nat.zero_le _)]
  simp only [opposed hu hp,side,FourLoop.correction]
  ring

theorem cross_four (hJ : 3 ≤ J) (hu : EvenLine u) (hp : p ≤ J) :
    changeAt (cyclic u) (spanGap J p) (spanGap J 3) =
      backward 4 u p + (flag 0 p - flag 2 p)*(read u 0 - read u 2) := by
  rw [changeAt,at_span u hp]
  have eq : spanGap J p = spanGap J 3 ↔ p = 3 := by
    constructor
    · intro h
      have v := congrArg ZMod.val h
      rw [span_val hp,span_val hJ] at v
      omega
    rintro rfl
    rfl
  simp only [eq,backward,flag]
  by_cases a : 4 ≤ p
  · have e : spanGap J p - spanGap J 3 = spanGap J (p-4) := by
      apply ZMod.val_injective
      rw [ZMod.val_sub (by rw [span_val hp,span_val hJ]; omega),span_val hJ,span_val hp,
        span_val (by omega)]
      omega
    simp [e,at_span u (by omega : p-4 ≤ J),a,show p ≠ 3 by omega,
      show 0 ≠ p by omega,show 2 ≠ p by omega]
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega) with rfl|rfl|rfl|rfl
  · have k : spanGap J 0-spanGap J 3 = -spanGap J 2 := by norm_num [spanGap]
    simp [k,hu.cyclic_neg,at_span u (by omega : 2 ≤ J)]
  · have k : spanGap J 1-spanGap J 3 = -spanGap J 1 := by norm_num [spanGap]
    simp [k,hu.cyclic_neg,at_span u (by omega : 1 ≤ J)]
  · have k : spanGap J 2-spanGap J 3 = -spanGap J 0 := by norm_num [spanGap]
    simp [k,hu.cyclic_neg,at_span u (Nat.zero_le _)]
  simp

end
end Theory.PlaneWave.FourLoop
