import math.BMNThreeSum
import math.BMNTrace

/-!
# Separating the two directions around a cyclic word
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix
variable {J p k : ℕ} {u : Line J}

def flag (i p : ℕ) : ℝ := if i = p then 1 else 0

def overlap (u : Line J) (p : ℕ) :=
  flag 0 p*(-12*read u 0+16*read u 1-4*read u 2) +
  flag 1 p*(16*read u 0-16*read u 1) +
  flag 2 p*(-4*read u 0+4*read u 2)

def side (u : Line J) (p : ℕ) :=
  120*changeAt (cyclic u) (spanGap J p) (spanGap J 0) -
  48*changeAt (cyclic u) (spanGap J p) (spanGap J 1) +
  8*changeAt (cyclic u) (spanGap J p) (spanGap J 2) + overlap u p

theorem marked (hp : p ≤ J) (hk : k ≤ J) :
    mark (spanGap J k) (spanGap J p) = flag k p + flag k (J-p) := by
  have a (i : ℕ) (hi : i ≤ J) : spanGap J p = spanGap J i ↔ i = p := by
    constructor
    · intro h
      have e := congrArg ZMod.val h
      rw [span_val hp,span_val hi] at e
      omega
    rintro rfl
    rfl
  rw [mark,span_rev hk]
  simp only [a _ hk,a _ (Nat.sub_le J k),show J-k=p ↔ k=J-p by omega,flag]

theorem overlap_eq (hJ : 2 ≤ J) (u : Line J) (hp : p ≤ J) :
    extra (cyclic u) 1 (spanGap J p) = overlap u p + overlap u (J-p) := by
  have a : (1:Site J) = spanGap J 0 := by simp [spanGap]
  have b : (1:Site J)+1 = spanGap J 1 := by norm_num [spanGap]
  have c : (1:Site J)+1+1 = spanGap J 2 := by norm_num [spanGap]
  rw [extra,c,b,a,marked hp hJ,marked hp (by omega : 1 ≤ J),marked hp (Nat.zero_le _),
    at_span u hJ,at_span u (by omega : 1 ≤ J),at_span u (Nat.zero_le _),overlap,overlap]
  ring

theorem opposed (hu : EvenLine u) (hp : p ≤ J) (q : Site J) :
    changeAt (cyclic u) (spanGap J p) (-q) =
      changeAt (cyclic u) (spanGap J (J-p)) q := by
  rw [← span_rev hp]
  unfold changeAt
  rw [hu.cyclic_neg,show -spanGap J p-q = -(spanGap J p - -q) by abel,hu.cyclic_neg]
  simp only [neg_eq_iff_eq_neg]

theorem sides (hJ : 2 ≤ J) (hu : EvenLine u) (hp : p ≤ J)
    {x y : Site J} (q : y-x = spanGap J p) :
    sweep 1 (word u) x y = side u p + side u (J-p) := by
  have t : x ≠ y := fun e => span_ne hp (q.symm.trans (sub_eq_zero.mpr e.symm))
  have a : (1:Site J) = spanGap J 0 := by simp [spanGap]
  have b : (1:Site J)+1 = spanGap J 1 := by norm_num [spanGap]
  have c : (1:Site J)+1+1 = spanGap J 2 := by norm_num [spanGap]
  have n₁ := a.trans_ne (span_ne (Nat.zero_le J))
  have n₂ := b.trans_ne (span_ne (by omega : 1 ≤ J))
  have n₃ := c.trans_ne (span_ne hJ)
  rw [word,sweep_eq n₁ n₂ n₃ t hu.cyclic_neg,hop_formula n₁ hu.cyclic_neg t,
    hop_formula n₂ hu.cyclic_neg t,hop_formula n₃ hu.cyclic_neg t,q,overlap_eq hJ u hp,c,b,a]
  simp only [opposed hu hp,side]
  ring

end
end Theory.PlaneWave.ThreeLoop
