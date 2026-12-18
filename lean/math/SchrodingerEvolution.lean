import math.FiniteClock
import math.FiniteRecords
import math.ContinuousLift

/-!
# Schrödinger evolution of an observed finite system

Use the same laboratory identification for every interval. No matrix
representatives, continuity, generator or equation of motion are inputs.
-/
namespace Theory
noncomputable section
open Matrix ModelOperations KadisonWigner StateCount QuantumTheory
open Clock

namespace Clock
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {N : ℕ} {D : ℝ → O.changesˣ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

/-- One Hamiltonian in units with ℏ = 1, implementing the original
evolution between every pair of clock readings. -/
structure Solution (O : Operations V) (D : ℝ → O.changesˣ) (C : V →ₗ[ℝ] M)
    (W : ℝ → M) (H : M) : Prop where
  identifies : Identifies O C
  hermitian : H.IsHermitian
  continuous : Continuous W
  unitary : ∀ t, (W t)ᴴ * W t = 1
  group : ∀ s t, W (s + t) = W s * W t
  implements : ∀ a b, ∀ x ∈ O.states,
    C (operator O (interval D a b) x) = conjN (W (b - a)) (C x)
  equation : ∀ t i j, HasDerivAt (fun s => W s i j) ((-(Complex.I • H) * W t) i j) t

variable {C : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ} {W : ℝ → Matrix (Fin N) (Fin N) ℂ}
  {H : Matrix (Fin N) (Fin N) ℂ}

/-- The actual history from the reference preparation, even if D 0
is a nonidentity change. -/
theorem Solution.history (s : Solution O D C W H) (a b : ℝ) {x : V} (hx : x ∈ O.states) :
    C (operator O (D b) x) = conjN (W (b - a)) (C (operator O (D a) x)) := by
  rw [← s.implements a b _ (moves O (allowed _ _) hx)]
  rw [← carries D a b, map_mul]
  rfl

/-- The vector equation holds for every initial vector, with the same H. -/
theorem Solution.state (s : Solution O D C W H) (ψ : Fin N → ℂ) (t : ℝ) :
    HasDerivAt (fun u => W u *ᵥ ψ) (-(Complex.I • (H *ᵥ (W t *ᵥ ψ)))) t := by
  rw [← smul_mulVec, ← neg_mulVec, mulVec_mulVec]
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (s.equation t i j).mul_const (ψ j))

/-- Representatives chosen separately at each time can be rephased
to the continuous group, without assuming a continuous choice. -/
theorem Solution.rephase (s : Solution O D C W H) (hn : 1 ≤ N) (U : ℝ → M)
    (hu : ∀ t, (U t)ᴴ * U t = 1)
    (acts : ∀ t, ∀ x ∈ O.states, C (operator O (interval D 0 t) x) = conjN (U t) (C x)) :
    ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1) ∧ ∀ t, W t = z t • U t := by
  have eq (t : ℝ) : Evolution.EqUpToPhase (W t) (U t) := by
    apply TimeReadout.phase ⟨0,hn⟩ (hu t)
    intro A hA
    obtain ⟨x,hx,rfl⟩ := s.identifies.states.surjOn hA
    simpa only [sub_zero, acts t x hx] using (s.implements 0 t x hx).symm
  unfold Evolution.EqUpToPhase at eq
  choose z norm same using eq
  exact ⟨z,norm,same⟩
end Clock
end
end Theory
