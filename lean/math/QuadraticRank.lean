import math.QuadraticTwoPulse
import math.QuadraticDictionary

/-!
# Finite-rank recovery across the collective and boundary sectors

The ranks and the one-particle realizations may both differ. With
a nonzero packet, at most two components per smooth source identify
the rank and the one-particle kernel simultaneously.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {N M : ℕ}

theorem colours_injective (a : 2 ≤ N) (b : 2 ≤ M) :
    ((↑(N^2-1 : ℕ) : ℂ)⁻¹ = (↑(M^2-1 : ℕ) : ℂ)⁻¹) ↔ N = M := by
  rw [inv_inj,Nat.cast_inj]
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have e : 1 ≤ N^2 := by nlinarith
  have d : 1 ≤ M^2 := by nlinarith
  have q : N^2 = M^2 := by omega
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) q

variable {H H' I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {x : I → H} {x' : I → H'} {α : Act I} {i : I}

theorem rank_positive (a : 2 ≤ N) : 0 < N^2-1 := by
  have : 4 ≤ N^2 := by nlinarith
  omega

set_option maxHeartbeats 600000 in
theorem two_ranks (a : 2 ≤ N) (b : 2 ≤ M) (h : Stationary α x) (k : Stationary α x')
    (v : x i ≠ 0) :
    (∀ J : Pulse I, J.n ≤ 2 →
      (leftModel (rank_positive a) x).response h J = (rightModel (rank_positive b) x').response k J) ↔
      N = M ∧ ∀ i j, ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ := by
  rw [measured_kernel _ _ _ _ v,colours_injective a b]

end
end Theory.QuadraticWords
