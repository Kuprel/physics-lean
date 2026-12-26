import math.BMNFourSides
import math.BMNThreeWalls

/-!
# Three independent contacts in the four-loop ring
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix
variable {J p : ℕ} {u : Line J}

def long (u : Line J) (p : ℕ) :=
  -1120*reflected 1 u p + 560*reflected 2 u p - 160*reflected 3 u p + 20*reflected 4 u p

def mix (β δ a b c x y z : ℝ) :=
  (-202-12*β)*a*x + (2*β-2-4*δ)*(a*y+b*x) +
    (-20-4*δ)*(a*z+c*x) + (56+8*δ)*b*y - 2*c*z

def close (β δ : ℝ) (u : Line J) (p : ℕ) :=
  2 * mix β δ (flag 0 p - flag 1 p) (flag 0 p - flag 2 p) (flag 0 p - flag 3 p)
    (read u 0-read u 1) (read u 0-read u 2) (read u 0-read u 3)

theorem side_eq (hJ : 3 ≤ J) (hu : EvenLine u) (hp : p ≤ J) (β δ : ℝ) :
    side β δ u p = long u p + close β δ u p := by
  have j : 2 ≤ J := by omega
  rw [side,cross_four hJ hu hp,crossing j hu hp,show spanGap J 0 = ((1:ℕ):Site J) from rfl,
    show spanGap J 1 = ((2:ℕ):Site J) from rfl,backward_change j hu (by decide) hp,
    backward_change j hu (by decide) hp]
  unfold FourLoop.correction long reflected mirror backward close mix flag
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ 4 ≤ p by omega) with rfl|rfl|rfl|rfl|h
  · norm_num; ring
  · norm_num; ring
  · norm_num; ring
  · norm_num; ring
  simp only [ite_eq_left h,ite_eq_left (by omega : 3 ≤ p),ite_eq_left (by omega : 2 ≤ p),
    ite_eq_left (by omega : 1 ≤ p),ite_eq_right (by omega : 0 ≠ p),ite_eq_right (by omega : 1 ≠ p),
    ite_eq_right (by omega : 2 ≠ p),ite_eq_right (by omega : 3 ≠ p)]
  ring

def pair (J p k : ℕ) := vecMulVec (wall J p) (wall J k)

def contacts (J : ℕ) (β δ : ℝ) :=
  (-202-12*β) • pair J 1 1 + (2*β-2-4*δ) • (pair J 1 2 + pair J 2 1) +
    (-20-4*δ) • (pair J 1 3 + pair J 3 1) + (56+8*δ) • pair J 2 2 -
    (2:ℝ) • pair J 3 3

theorem pair_apply (u : Line J) (p k : ℕ) :
    pair J p k *ᵥ u = (wall J k ⬝ᵥ u) • wall J p := by
  rw [pair,vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

theorem contacts_even (u : Line J) (β δ : ℝ) : EvenLine (contacts J β δ *ᵥ u) := by
  simp only [contacts,add_mulVec,smul_mulVec,pair_apply,sub_eq_add_neg,← neg_smul]
  repeat' first | exact wall_even _ _ | apply EvenLine.smul | apply EvenLine.add

theorem contacts_read (hJ : 3 ≤ J) (hu : EvenLine u) (hp : p ≤ J) (β δ : ℝ) :
    read (contacts J β δ *ᵥ u) p = close β δ u p + close β δ u (J-p) := by
  simp only [contacts,sub_mulVec,add_mulVec,smul_mulVec,pair_apply,
    read_sub,read_add,read_scale,wall_dot hu (show 1 ≤ J by omega),
    wall_dot hu (show 2 ≤ J by omega),wall_dot hu hJ]
  simp only [wall,read_sub,ends_read _ hp,close,mix]
  ring

end
end Theory.PlaneWave.FourLoop
