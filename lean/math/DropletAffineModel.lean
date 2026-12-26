import math.DropletAffineMoments
import math.DropletAffineFock

/-!
# The disk fixes the size of the oscillator realization

The dimension in this example follows from the disk vacuum energy.
Universality of the centered norm uses the three brackets, not the
choice of realization.
-/
namespace Theory.Droplet.Affine
noncomputable section
set_option autoImplicit false
open CompletedFock QuantumField Oscillator

variable {M : Type*} [Fintype M] {N : ℕ}

theorem oscillator_iff (hn : 0 < N) (i : M) :
    Quantization N embed 1 (fockLower i) (fockRaise i) (destroy M) (create M) (hamiltonian M)
      ↔ Fintype.card M = N^2 := by
  classical
  constructor
  · intro h
    have e := h.bottom
    rw [Oscillator.bottom,disk_value] at e
    have v : (Fintype.card M:ℂ)/2 = Complex.ofReal ((N:ℝ)^2/2) :=
      smul_left_injective ℂ (one_ne_zero : (1:Fock M) ≠ 0) e
    push_cast at v
    exact_mod_cast (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp v
  intro c
  refine ⟨CompletedFock.injective,Edge.normalized_vacuum,fockLower_one i,ground,?_,
      ladder_adjoint i,Oscillator.adjoint,⟨⟨1,2,4⟩,coefficients hn,?_,cross i,total⟩⟩
  · rw [Oscillator.bottom,disk_value,c]
    push_cast
    rfl
  rw [fock_commutator,ite_eq_left rfl,one_smul]

abbrev Modes (N : ℕ) := Option (Fin (N^2-1))
abbrev center (N : ℕ) : Modes N := none

theorem example_exists (hn : 0 < N) :
    Quantization N embed 1 (fockLower (center N)) (fockRaise (center N))
      (destroy (Modes N)) (create (Modes N)) (hamiltonian (Modes N)) := by
  rw [oscillator_iff hn,Fintype.card_option,Fintype.card_fin,Nat.sub_add_cancel (by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))]

def standard (N : ℕ) :=
  ‖embed (relative (fockRaise (center N)) (create (Modes N)) 1)‖ / (N:ℝ)^2

theorem standard_sq (hn : 0 < N) :
    standard N ^ 2 = 2 * ((N:ℝ)^2 - 1) / (N:ℝ)^4 := by
  rw [standard,div_pow,(example_exists hn).relative_norm hn,← pow_mul]

theorem standard_pos (h : 2 ≤ N) : 0 < standard N := by
  have b : 1 < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have d : 0 < (N:ℝ)^2-1 := by nlinarith
  have z : 0 < standard N ^ 2 := by rw [standard_sq (by omega)]; positivity
  have v : 0 ≤ standard N := by unfold standard; positivity
  exact lt_of_le_of_ne v (by intro e; rw [← e] at z; norm_num at z)

theorem independent {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : V →ₗ[ℂ] H} {Ω : V} {A C L R E : Module.End ℂ V}
    (h : Quantization N j Ω A C L R E) (hn : 0 < N) :
    ‖j (relative C R Ω)‖ / (N:ℝ)^2 = standard N := by
  rw [standard]
  congr 1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((h.relative_norm hn).trans ((example_exists hn).relative_norm hn).symm)

end
end Theory.Droplet.Affine
