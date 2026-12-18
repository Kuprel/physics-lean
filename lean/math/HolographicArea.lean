import math.BoundaryAlgebra

/-!
# Complementary recovery gives a common area term

For a single factor the correction is a scalar. We compute it from the
encoding, then prove it is the entanglement entropy across the boundary
of any encoded product basis vector. No identification with a geometric
surface or Newton constant is presumed.

See Harlow, *The Ryu–Takayanagi Formula from Quantum Error Correction*,
arXiv:1607.03901, for the finite-dimensional code interpretation.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite ComplementRecovery Universal Shannon Entanglement Real
  RelativeEntropy QuantumChannels
open scoped ComplexOrder Kronecker

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {V : Matrix (A × B) (X × Y) ℂ} {ρ σ : Matrix (X × Y) (X × Y) ℂ}

/-- X can be represented on A and Y on B by state-independent operators. -/
structure Complementary (V : Matrix (A × B) (X × Y) ℂ) : Prop where
  iso : Vᴴ * V = 1
  left : Represents (exchange V)
  right : Represents V

def areaTerm (V : Matrix (A × B) (X × Y) ℂ) :=
  vonNeumann 1 (kept V (flat X ⊗ₖ flat Y)) - log (Fintype.card Y)

theorem Complementary.swap (h : Complementary V) : Complementary (exchange V) :=
  ⟨exchange_iso h.iso,h.right,h.left⟩

variable [Nonempty X] [Nonempty Y]

theorem Complementary.area (h : Complementary V) (x : X) :
    areaTerm V = vonNeumann 1 (lost (slice V x) (flat Y)) := by
  rw [areaTerm,marginal h.iso h.left x,ptraceA_kronecker,flat_trace,one_smul,
    (all_states (slice_iso h.iso x) (h.right.at_slice x) (flat_pos Y) (flat_trace Y)).2,
    flat_entropy,add_sub_cancel_left]

theorem Complementary.edge (h : Complementary V) (x : X) (y : Y) :
    areaTerm V = vonNeumann 1 (ptraceB (ketbra (fun a => V a (x,y)) (fun a => V a (x,y)))) := by
  rw [h.area x,← (all_states (slice_iso h.iso x) (h.right.at_slice x)
    (probe_pos (some y)) (probe_trace _)).1]
  rw [probe_some,lost,ketbra,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    mulVec_single_one]
  rfl

theorem Complementary.same_area (h : Complementary V) : areaTerm V = areaTerm (exchange V) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [h.edge x y,h.swap.edge y x,pure_reduced_entropy]
  rfl

theorem Complementary.formula (h : Complementary V) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    vonNeumann 1 (kept V ρ) = vonNeumann 1 (ptraceA ρ) + areaTerm V := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [marginal h.iso h.left x,h.area x]
  exact (all_states (slice_iso h.iso x) (h.right.at_slice x)
    (ptraceA_posSemidef hp) ((ptraceA_trace ρ).trans ht)).2

theorem Complementary.both (h : Complementary V) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    vonNeumann 1 (lost V ρ) = vonNeumann 1 (ptraceB ρ) + areaTerm V ∧
    vonNeumann 1 (kept V ρ) = vonNeumann 1 (ptraceA ρ) + areaTerm V := by
  refine ⟨?_,h.formula hp ht⟩
  have t : (exchange ρ).trace = 1 := (ptraceA_trace _).symm.trans ((ptraceB_trace ρ).trans ht)
  have e := h.swap.formula (ρ := exchange ρ) (hp.submatrix _) t
  rw [← exchange_lost,exchange_twice,exchange_twice,← h.same_area] at e
  exact e

theorem Complementary.bound (h : Complementary V) :
    log (Fintype.card Y) + areaTerm V ≤ log (Fintype.card B) := by
  have e := EntropyContinuity.entropy_range (kept_pos V ((flat_pos X).kronecker (flat_pos Y)))
    (by rw [kept_trace h.iso,trace_kronecker,flat_trace,flat_trace,one_mul])
  unfold areaTerm
  linarith only [e.2]

/-- A dimension bound on the number of edge degrees of freedom. -/
theorem Complementary.size (h : Complementary V) :
    0 ≤ areaTerm V ∧
    log (Fintype.card X) + areaTerm V ≤ log (Fintype.card A) ∧
    log (Fintype.card Y) + areaTerm V ≤ log (Fintype.card B) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hn := EntropyContinuity.entropy_range (lost_pos (slice V x) (flat_pos Y))
    ((lost_trace (slice_iso h.iso x) _).trans (flat_trace Y))
  refine ⟨by rw [h.area x]; exact hn.1,?_,h.bound⟩
  rw [h.same_area]
  exact h.swap.bound

theorem Complementary.relative (h : Complementary V) (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    relativeEntropy (kept V ρ) (kept V σ) = relativeEntropy (ptraceA ρ) (ptraceA σ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [marginal h.iso h.left x,marginal h.iso h.left x]
  exact HolographicCode.relative (slice_iso h.iso x)
    ((criterion (slice_iso h.iso x)).mpr (h.right.at_slice x))
    (ptraceA_posSemidef hp) (ptraceA_posSemidef hq)

theorem Complementary.decoder (h : Complementary V) :
    ∃ D : Matrix B B ℂ →ₗ[ℂ] Matrix Y Y ℂ, IsChannel D ∧
      ∀ ρ, D (kept V ρ) = ptraceA ρ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨D,hD,d⟩ := (criterion (slice_iso h.iso x)).mpr (h.right.at_slice x)
  exact ⟨D,hD,fun ρ => by rw [marginal h.iso h.left x]; exact d _⟩

end
end Theory.HolographicCode
