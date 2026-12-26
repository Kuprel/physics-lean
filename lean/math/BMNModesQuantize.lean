import math.BMNModesSelection
import math.BMNModesBasis

/-!
# Normal ordered matrix elements between distinct pairs
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Finset

/-- On a symmetric two-boson tensor, annihilating one particle restricts
one variable and contributes √2. The second annihilation contributes 1. -/
def remove (i : ℤ) (ψ : Tensor) (j : ℤ) := √2*ψ i j

def element (M : ℕ) (g : ℝ) (X Y : Tensor) :=
  ∑ i ∈ shell M, ∑ k ∈ shell M, ∑ j ∈ shell M, ∑ l ∈ shell M,
    remove i X k * coeff g i k j l * remove j Y l

theorem ordering (M : ℕ) (g : ℝ) (X Y : Tensor) :
    element M g X Y = 2*dot M X (fun i k => dot M Y (coeff g i k)) := by
  unfold element dot remove
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  rw [show √2*X i k*coeff g i k j l*(√2*Y j l) =
      (√2)^2*(X i k*(Y j l*coeff g i k j l)) by ring,sq_sqrt (by norm_num)]

def channel (g : ℝ) (i j : ℤ) := coupling g (i,j) (-i,-j)

theorem direct (g : ℝ) (i j : ℤ) : coeff g i (-i) j (-j) = channel g i j := by
  simp [coeff,channel]

theorem channel_flip (g : ℝ) (i j : ℤ) : channel g (-i) (-j) = channel g i j := by
  simp only [channel,neg_neg]
  exact coupling_swap _ _ _

theorem channel_symm (g : ℝ) (i j : ℤ) : channel g i j = channel g j i := by
  rw [channel,channel,coupling,block_symm _ i j,block_symm _ (-i) (-j)]
  rfl

def transition (g : ℝ) (m n : ℕ) :=
  4*(channel g m n + channel g m (-(n:ℤ)))/(size m*size n)

theorem entry {m n M : ℕ} (hm : m ≤ M) (hn : n ≤ M) (g : ℝ) :
    element M g (pair m) (pair n) = transition g m n := by
  rw [ordering,dot,pair_sum hm,dot,dot,pair_sum hn,pair_sum hn]
  simp only [coeff,add_neg_cancel,neg_add_cancel,ite_true]
  have a : coupling g (-(m:ℤ),n) (m,-(n:ℤ)) = channel g m (-n) := by
    rw [channel,neg_neg,coupling_swap]
  have b : coupling g (-(m:ℤ),-(n:ℤ)) (m,n) = channel g m n :=
    coupling_swap _ _ _
  rw [a,b,transition]
  unfold channel
  simp only [neg_neg]
  ring

end
end Theory.PlaneWave.Modes
