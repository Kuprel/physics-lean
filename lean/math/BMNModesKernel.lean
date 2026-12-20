import math.BMNModesBlock

/-!
# The four-wave interaction from the metric derivative
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Sphere Finset

def cross (g : ℝ) (x y : Data) :=
  (x.u*y.u - 2*g*(x.u*y.w + x.w*y.u) - (x.v+g*x.w)*(y.v+g*y.w) + 4*g*x.c*y.c)/8

theorem cross_self (g : ℝ) (x : Data) : cross g x x = quartic x g := by
  unfold cross quartic
  ring

theorem cross_swap (g : ℝ) (x y : Data) : cross g x y = cross g y x := by
  unfold cross
  ring

variable {ι : Type}

theorem cross_left (g : ℝ) (S : Finset ι) (a : ι → ℝ) (X : ι → Data) (y : Data) :
    cross g (synthesis S a X) y = ∑ i ∈ S, a i * cross g (X i) y := by
  simp only [cross,synthesis,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem polarize (g : ℝ) (S : Finset ι) (a : ι → ℝ) (X : ι → Data) :
    quartic (synthesis S a X) g =
      ∑ i ∈ S, ∑ j ∈ S, a i * a j * cross g (X i) (X j) := by
  rw [← cross_self,cross_left]
  apply sum_congr rfl
  intro i _
  rw [cross_swap,cross_left,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cross_swap,mul_assoc]

def coupling (g : ℝ) (q r : Link) := cross g (block g q.1 q.2) (block g r.1 r.2)

theorem coupling_swap (g : ℝ) (q r : Link) : coupling g q r = coupling g r q :=
  cross_swap _ _ _

theorem coupling_flip (g : ℝ) (q r : Link) : coupling g q.swap r = coupling g q r := by
  simp only [coupling,Prod.fst_swap,Prod.snd_swap]
  rw [block_symm _ q.2 q.1]

theorem local_four (S : Band) (p : Packet) (g t σ : ℝ) :
    quartic (alongString S p g t σ) g =
      ∑ q ∈ S ×ˢ S, ∑ r ∈ S ×ˢ S,
        interference p g t σ q * interference p g t σ r * coupling g q r := by
  rw [combine,polarize]
  rfl

end
end Theory.PlaneWave.Modes
