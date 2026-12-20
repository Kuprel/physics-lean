import math.BMNFourLocal
import math.BMNThreeSum

/-!
# Summing the five-site interaction around a ring
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Finset
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

omit [DecidableEq G] in
theorem segment {d : G} (hd : d ≠ 0) (h₂ : d+d ≠ 0) (h₃ : d+d+d ≠ 0)
    (h₄ : d+d+d+d ≠ 0) {C : G → ℝ} (hc : ∀ q, C (-q) = C q) (a : G) :
    Five a (a+d) (a+(d+d)) (a+(d+d+d)) (a+(d+d+d+d)) (translate C) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,translate_identical hc,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [translate,add_assoc,hd,h₂,show d+(d+d) ≠ 0 by rwa [← add_assoc],
    show d+(d+(d+d)) ≠ 0 by simpa only [add_assoc] using h₄]

def correction (β δ u1 u2 u3 u4 w1 w2 w3 w4 : ℝ) :=
  w1*(176*u1 - 272*u2 + 72*u3 + 24*u4 + β*(-16*u1 + 20*u2 - 4*u3) + δ*(-16*u1 + 16*u2 - 8*u3 + 8*u4)) +
  w2*(-272*u1 + 336*u2 - 24*u3 - 40*u4 + β*(20*u1 - 24*u2 + 4*u3) + δ*(16*u1 - 8*u3 - 8*u4)) +
  w3*(72*u1 - 24*u2 - 48*u3 + β*(-4*u1 + 4*u2) + δ*(-8*u1 - 8*u2 + 16*u3)) +
  w4*(24*u1 - 40*u2 + 16*u4 + δ*(8*u1 - 8*u2))

variable [Fintype G]

theorem contact_sum (β δ u1 u2 u3 u4 : ℝ) (d x y : G) :
    (∑ a, collide β δ a (a+d) (a+(d+d)) (a+(d+d+d)) (a+(d+d+d+d)) u1 u2 u3 u4 x y) =
      correction β δ u1 u2 u3 u4 (mark d (y-x)) (mark (d+d) (y-x))
        (mark (d+d+d) (y-x)) (mark (d+d+d+d) (y-x)) := by
  have k (r : G) : (∑ a, hit a (a+r) x y) = mark r (y-x) := by
    simpa using mark_sum x y 0 r
  simp only [collide,sum_add_distrib,← sum_mul,k,mark_sum,show d+d+d-d = d+d by abel,
    show d+d-d=d by abel,show d+d+d-(d+d)=d by abel,show d+d+d+d-d=d+d+d by abel,
    show d+d+d+d-(d+d)=d+d by abel,show d+d+d+d-(d+d+d)=d by abel,correction]
  ring

theorem travel_sum (d : G) (F : PairState G) (x y : G) :
    (∑ a, travel a (a+d) (a+(d+d)) (a+(d+d+d)) (a+(d+d+d+d)) F x y) =
      -560*hops d F x y + 280*hops (d+d) F x y - 80*hops (d+d+d) F x y +
        10*hops (d+d+d+d) F x y := by
  have k (r : G) : (∑ a, bond (a+d) (a+(d+r)) F x y) = hops r F x y := by
    simpa [add_assoc,hops] using (Equiv.sum_comp (Equiv.addRight d)
      (fun a => bond a (a+r) F x y) :
      (∑ a, bond (a+d) (a+d+r) F x y) = hops r F x y)
  simp only [travel,sum_add_distrib,sum_sub_distrib,← mul_sum,add_assoc,k]
  unfold hops
  ring

def circuit (β δ : ℝ) (d : G) (F : PairState G) (x y : G) :=
  ∑ a, density β δ a (a+d) (a+(d+d)) (a+(d+d+d)) (a+(d+d+d+d)) F x y

theorem circuit_eq (β δ : ℝ) {d x y : G} (hd : d ≠ 0) (h₂ : d+d ≠ 0)
    (h₃ : d+d+d ≠ 0) (h₄ : d+d+d+d ≠ 0) (xy : x ≠ y)
    {C : G → ℝ} (hc : ∀ q, C (-q) = C q) :
    circuit β δ d (translate C) x y =
      -560*hops d (translate C) x y + 280*hops (d+d) (translate C) x y -
      80*hops (d+d+d) (translate C) x y + 10*hops (d+d+d+d) (translate C) x y +
      correction β δ (C d) (C (d+d)) (C (d+d+d)) (C (d+d+d+d))
        (mark d (y-x)) (mark (d+d) (y-x)) (mark (d+d+d) (y-x)) (mark (d+d+d+d) (y-x)) := by
  have r (a : G) := (segment hd h₂ h₃ h₄ hc a).reduce β δ xy
  unfold Reduced at r
  simp only [circuit,r,show ∀ a r, translate C a (a+r) = C r by simp [translate],
    sum_add_distrib,travel_sum,contact_sum]

end
end Theory.PlaneWave.FourLoop
