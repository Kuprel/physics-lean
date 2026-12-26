import math.BMNThreeDensity
import math.BMNHops

/-!
# Summing all local four-site terms without discarding double hits
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Equiv Finset

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

def mark (d q : G) : ℝ :=
  (if q = d then 1 else 0) + (if q = -d then 1 else 0)

def extra (C : G → ℝ) (d q : G) :=
  mark d q * (-12*C d + 16*C (d+d) - 4*C (d+d+d)) +
  mark (d+d) q * (16*C d - 16*C (d+d)) +
  mark (d+d+d) q * (-4*C d + 4*C (d+d+d))

variable [Fintype G]

def sweep (d : G) (F : PairState G) (x y : G) :=
  ∑ a, localThree a (a+d) (a+(d+d)) (a+(d+d+d)) F x y

theorem mark_sum (x y b c : G) :
    (∑ a, hit (a+b) (a+c) x y) = mark (c-b) (y-x) := by
  have k (a b c : G) : x = a+b ∧ y = a+c ↔ x-b = a ∧ y-x = c-b := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨by abel,by abel⟩
    rintro ⟨rfl,h⟩
    exact ⟨by abel,by rw [show x-b+c = c-b+x by abel,← h]; abel⟩
  simp only [hit,k,ite_and,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,mark,neg_sub]

theorem contact_sum (C : G → ℝ) (d x y : G) :
    (∑ a, contact a (a+d) (a+(d+d)) (a+(d+d+d)) (translate C) x y) =
      extra C d (y-x) := by
  have k (r : G) : (∑ a, hit a (a+r) x y) = mark r (y-x) := by
    simpa using mark_sum x y 0 r
  have p (a : G) :
      translate C (a+d) (a+(d+d+d)) = C (d+d) ∧
      translate C (a+d) (a+(d+d)) = C d ∧
      translate C (a+(d+d)) (a+(d+d+d)) = C d := by
    simp only [translate,add_sub_add_left_eq_sub]
    rw [show d+d+d-d = d+d by abel,show d+d-d=d by abel,show d+d+d-(d+d)=d by abel]
    simp
  simp only [contact,fun a => (p a).1,fun a => (p a).2.1,fun a => (p a).2.2,
    show ∀ a r, translate C a (a+r) = C r by simp [translate],sum_add_distrib,
    ← sum_mul,k,mark_sum,show d+d+d-d = d+d by abel,show d+d-d=d by abel,
    show d+d+d-(d+d)=d by abel,extra]
  ring

theorem sweep_eq {d x y : G} (hd : d ≠ 0) (h₂ : d+d ≠ 0) (h₃ : d+d+d ≠ 0)
    (xy : x ≠ y) {C : G → ℝ} (hc : ∀ q, C (-q) = C q) :
    sweep d (translate C) x y =
      60*hops d (translate C) x y - 24*hops (d+d) (translate C) x y +
      4*hops (d+d+d) (translate C) x y + extra C d (y-x) := by
  have each (a : G) := reduce_four (a := a) (b := a+d) (c := a+(d+d))
    (d := a+(d+d+d)) (by simp [hd]) (by simp [h₂]) (by simp [h₃])
    (by simp [hd]) (by simp [add_assoc, h₂]) (by simp [hd]) xy (translate_identical hc)
  have k : (∑ a, bond (a+d) (a+(d+d)) (translate C) x y) = hops d (translate C) x y := by
    simpa [add_assoc,hops] using (Equiv.sum_comp (Equiv.addRight d)
      (fun a => bond a (a+d) (translate C) x y) :
      (∑ a, bond (a+d) (a+d+d) (translate C) x y) = hops d (translate C) x y)
  simp only [sweep,each,reduced,sum_add_distrib,sum_sub_distrib,← mul_sum,k,contact_sum]
  unfold hops
  ring

end
end Theory.PlaneWave.ThreeLoop
