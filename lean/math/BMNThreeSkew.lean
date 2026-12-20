import math.BMNThreeTwist
import math.BMNThreeEdges

/-!
# The change of basis as a commutator with a rank-one contact
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Finset Matrix
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]

theorem twist_eq {d x y : G} (hd : d ≠ 0) (h₂ : d+d ≠ 0) (h₃ : d+d+d ≠ 0)
    (xy : x ≠ y) {C : G → ℝ} (hc : ∀ q, C (-q) = C q) :
    twistSum d (translate C) x y =
      2*((mark d (y-x)-mark (d+d) (y-x))*(C d-C (d+d+d)) -
        (mark d (y-x)-mark (d+d+d) (y-x))*(C d-C (d+d))) := by
  have each (a : G) := localized_twist (a := a) (b := a+d) (c := a+(d+d))
    (d := a+(d+d+d)) (by simp [hd]) (by simp [h₂]) (by simp [h₃])
    (by simp [hd]) (by simp [add_assoc,h₂]) (by simp [hd]) xy (translate_identical hc)
  have k (r : G) : (∑ a, hit a (a+r) x y) = mark r (y-x) := by
    simpa using mark_sum x y 0 r
  have p (a : G) :
      translate C (a+d) (a+(d+d+d)) = C (d+d) ∧
      translate C (a+d) (a+(d+d)) = C d ∧
      translate C (a+(d+d)) (a+(d+d+d)) = C d := by
    simp only [translate,add_sub_add_left_eq_sub]
    rw [show d+d+d-d = d+d by abel,show d+d-d=d by abel,show d+d+d-(d+d)=d by abel]
    simp
  simp only [twistSum,each,localized,fun a => (p a).1,fun a => (p a).2.1,fun a => (p a).2.2,
    show ∀ a r, translate C a (a+r) = C r by simp [translate],sum_sub_distrib,
    ← sum_mul,sum_add_distrib,k,mark_sum,show d+d+d-d = d+d by abel,
    show d+d-d=d by abel,show d+d+d-(d+d)=d by abel]
  ring

variable {J : ℕ} {u : Line J}

def skew (J : ℕ) := (2:ℝ) •
  (vecMulVec (wall J 1) (wall J 2) - vecMulVec (wall J 2) (wall J 1))

theorem skew_apply (u : Line J) :
    skew J *ᵥ u = (2:ℝ) • ((wall J 2 ⬝ᵥ u) • wall J 1 - (wall J 1 ⬝ᵥ u) • wall J 2) := by
  rw [skew,smul_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec]
  congr 2 <;> funext i <;> exact mul_comm _ _

theorem commutator (hJ : 2 ≤ J) (u : Line J) :
    skew J *ᵥ u = (1/2:ℝ) •
      (first J *ᵥ (outer J 1 *ᵥ u) - outer J 1 *ᵥ (first J *ᵥ u)) := by
  rw [skew_apply,outer_apply,outer_apply,mulVec_smul,paired,first_wall hJ,add_dotProduct,
    smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul]
  module

theorem skew_even (u : Line J) : EvenLine (skew J *ᵥ u) := by
  rw [skew_apply,sub_eq_add_neg,← neg_smul]
  exact (((wall_even J 1).smul _).add ((wall_even J 2).smul _)).smul _


theorem skew_action (hJ : 2 ≤ J) (hu : EvenLine u) (x y : Site J) (h : x ≠ y) :
    2*twistSum 1 (word u) x y = word (skew J *ᵥ u) x y := by
  obtain ⟨p,hp,q⟩ := gap_exists (sub_ne_zero.mpr (Ne.symm h))
  have a : (1:Site J) = spanGap J 0 := by simp [spanGap]
  have b : (1:Site J)+1 = spanGap J 1 := by norm_num [spanGap]
  have c : (1:Site J)+1+1 = spanGap J 2 := by norm_num [spanGap]
  have n₁ := a.trans_ne (span_ne (Nat.zero_le J))
  have n₂ := b.trans_ne (span_ne (by omega : 1 ≤ J))
  have n₃ := c.trans_ne (span_ne hJ)
  rw [word,twist_eq n₁ n₂ n₃ h hu.cyclic_neg,word,translate,q,at_span _ hp,c,b,a,
    marked hp hJ,marked hp (by omega : 1 ≤ J),marked hp (Nat.zero_le _),
    at_span u hJ,at_span u (by omega : 1 ≤ J),at_span u (Nat.zero_le _),
    skew_apply,read_scale,read_sub,read_scale,read_scale,wall_dot hu hJ,wall_dot hu (by omega)]
  simp only [wall,read_sub,ends_read _ hp]
  ring

theorem diagrams_action (hJ : 2 ≤ J) (hu : EvenLine u) (r : ℝ)
    (x y : Site J) (h : x ≠ y) :
    diagrams r 1 (word u) x y = word ((third J+r • skew J) *ᵥ u) x y := by
  have a : (1:Site J) = spanGap J 0 := by simp [spanGap]
  have b : (1:Site J)+1 = spanGap J 1 := by norm_num [spanGap]
  have c : (1:Site J)+1+1 = spanGap J 2 := by norm_num [spanGap]
  rw [diagram_sum (a.trans_ne (span_ne (Nat.zero_le J))) (b.trans_ne (span_ne (by omega)))
    (c.trans_ne (span_ne hJ)) hu.identical,third_action hJ hu x y h,add_mulVec,
    smul_mulVec,word_add,word_scale,← skew_action hJ hu x y h]
  ring

end
end Theory.PlaneWave.ThreeLoop
