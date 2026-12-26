import math.BMNRing

/-!
# Reduction of the two planar operators at every trace length
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix
variable {J : ℕ} {u : Line J} {d p : ℕ}

theorem backward_change (hJ : 2 ≤ J) (hu : EvenLine u) (hd : d ≤ 2) (hp : p ≤ J) :
    changeAt (cyclic u) (spanGap J p) (d:Site J) = backward d u p := by
  have a : (d:Site J).val = d := ZMod.val_natCast_of_lt (by omega)
  unfold changeAt backward
  by_cases small : d ≤ p
  · have diff : spanGap J p - (d:Site J) = spanGap J (p-d) := by
      apply ZMod.val_injective
      rw [ZMod.val_sub (by rw [a,span_val hp]; omega),a,span_val hp,
        span_val (by omega)]
      omega
    have ne : spanGap J p ≠ (d:Site J) := by
      intro q
      have e := congrArg ZMod.val q
      rw [span_val hp,a] at e
      omega
    rw [ite_eq_right ne,ite_eq_left small,diff,at_span u hp,at_span u (by omega)]
  rw [ite_eq_right small]
  by_cases eq : p+1 = d
  · rw [ite_eq_left (by rw [spanGap,eq])]
  have e : p = 0 := by omega
  have f : d = 2 := by omega
  subst p d
  have neg : spanGap J 0 - (↑(2:ℕ):Site J) = -spanGap J 0 := by
    simp [spanGap]
    ring
  rw [neg,hu.cyclic_neg,sub_self,ite_self]

theorem forward_change (hJ : 2 ≤ J) (hu : EvenLine u) (hd : d ≤ 2) (hp : p ≤ J) :
    changeAt (cyclic u) (spanGap J p) (-(d:Site J)) = forward d u p := by
  rw [← hu.flip _ hp,← backward_change hJ hu hd (Nat.sub_le J p),← span_rev hp]
  unfold changeAt
  simp only [neg_eq_iff_eq_neg,hu.cyclic_neg,show -spanGap J p - (d:Site J) =
    -(spanGap J p - -(d:Site J)) by abel]

theorem line_hops (hJ : 2 ≤ J) (hu : EvenLine u) (hd : d ≤ 2) (hd' : 0 < d)
    (hp : p ≤ J) {x y : Site J} (h : y-x = spanGap J p) :
    hops (d:Site J) (word u) x y = 2*read (jump J d *ᵥ u) p := by
  have a : (d:Site J) ≠ 0 :=
    ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt (by omega)]; exact hd')
  have b : x ≠ y := by
    rintro rfl
    rw [sub_self] at h
    exact span_ne hp h.symm
  rw [word,hop_formula a hu.cyclic_neg b,h,backward_change hJ hu hd hp,
    forward_change hJ hu hd hp,read_jump d u hp]

def first (J : ℕ) : Operator J := (4:ℝ) • jump J 1
def second (J : ℕ) : Operator J := (-16:ℝ) • jump J 1 + (4:ℝ) • jump J 2

theorem planar (hJ : 2 ≤ J) (hu : EvenLine u) (hp : p ≤ J) {x y : Site J}
    (h : y-x = spanGap J p) :
    oneLoop 1 (word u) x y = read (first J *ᵥ u) p ∧
    twoLoop 1 (word u) x y = read (second J *ᵥ u) p := by
  have a := line_hops hJ hu (d := 1) (by decide) (by decide) hp h
  have b := line_hops hJ hu (d := 2) (by decide) (by decide) hp h
  have b2 : (1:Site J)+1 = (↑(2:ℕ) : Site J) := by norm_num
  have n1 := span_ne (by omega : 0 ≤ J)
  have n2 := span_ne (by omega : 1 ≤ J)
  simp only [spanGap,Nat.zero_add,Nat.cast_one] at n1 n2 a
  constructor
  · rw [sum_one,a,first,smul_mulVec,read_scale]
    ring
  · rw [sum_two n1 (b2 ▸ n2) hu.identical,a,b2,b,second,add_mulVec,
      smul_mulVec,smul_mulVec,read_add,read_scale,read_scale]
    ring

end
end Theory.PlaneWave
