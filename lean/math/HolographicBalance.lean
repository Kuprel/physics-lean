import math.HolographicConverse

/-!
# Exact changes in total entropy and correlations

For a factor code with complementary recovery the total entropy is
unchanged and the mutual information increases by twice the area term.
The partial relative entropy identities characterize complementary
recovery, including for singular states.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Composite Universal Shannon Entanglement ConditionalInformation
  QuantumChannels RelativeEntropy TraceDistance
open scoped ComplexOrder Kronecker

/-- Rectangular isometries can add zero eigenvalues without changing entropy. -/
theorem isometry_entropy {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    {V : Matrix A K ℂ} (hv : Vᴴ * V = 1) {ρ : Matrix K K ℂ} (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (k : ℝ) :
    vonNeumann k (V * ρ * Vᴴ) = vonNeumann k ρ := by
  obtain ⟨ψ,_,rfl⟩ := purification hp ht
  let w := fun i : A × K => (V *ᵥ column ψ i.2) i.1
  have e : V * ptraceB (ketbra ψ ψ) * Vᴴ = ptraceB (ketbra w w) := by
    rw [← traced]
    ext i j
    rw [Matrix.sum_apply,ptraceB_apply]
    rfl
  have f : ptraceA (ketbra w w) = ptraceA (ketbra ψ ψ) := by
    ext i j
    change (ketbra (V *ᵥ column ψ i) (V *ᵥ column ψ j)).trace =
      (ketbra (column ψ i) (column ψ j)).trace
    rw [ketbra,ketbra,← Matrix.mul_vecMulVec,Matrix.star_mulVec,
      ← Matrix.vecMulVec_mul,← Matrix.mul_assoc,trace_mul_cycle,hv,Matrix.one_mul]
  rw [e,pure_reduced_entropy k w,pure_reduced_entropy k ψ,f]

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  [Nonempty X] [Nonempty Y] {V : Matrix (A × B) (X × Y) ℂ}
  {ρ σ : Matrix (X × Y) (X × Y) ℂ}

theorem Complementary.correlations (h : Complementary V) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mutualInformation 1 (V * ρ * Vᴴ) = mutualInformation 1 ρ + 2 * areaTerm V := by
  obtain ⟨a,b⟩ := h.both hp ht
  unfold mutualInformation
  unfold lost at a
  unfold kept at b
  rw [a,b,isometry_entropy h.iso hp ht]
  ring

/-- Relative entropies agree across the cut for the indicated side. -/
def Matches (V : Matrix (A × B) (X × Y) ℂ) : Prop :=
  ∀ ρ σ : Matrix (X × Y) (X × Y) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    σ.PosSemidef → σ.trace = 1 →
    relativeEntropy (lost V ρ) (lost V σ) = relativeEntropy (ptraceB ρ) (ptraceB σ)

theorem Complementary.matches (h : Complementary V) : Matches V := by
  intro ρ σ hp _ hq _
  have e := h.swap.relative (ρ := exchange ρ) (σ := exchange σ)
    (hp.submatrix _) (hq.submatrix _)
  rw [← exchange_lost,← exchange_lost,exchange_twice,exchange_twice,exchange_twice] at e
  exact e

theorem Matches.represents (hm : Matches V) (hv : Vᴴ * V = 1) : Represents V := by
  apply (privacy_iff hv).mpr
  intro P Q h
  rw [← output_eq,← output_eq]
  refine extend_agreement (reduced_channel (X := X) (Y := Y)) ?_ (by rw [reduced_eq,reduced_eq,h])
  intro U T hu tu ht tt e
  rw [reduced_eq,reduced_eq] at e
  rw [output_eq,output_eq]
  apply (eq_zero_iff (lost_pos V hu) (lost_pos V ht)
    ((lost_trace hv _).trans tu) ((lost_trace hv _).trans tt)).mp
  rw [hm U T hu tu ht tt,e,RelativeEntropy.self]

theorem relative_characterization (hv : Vᴴ * V = 1) :
    Complementary V ↔ Matches V ∧ Matches (exchange V) :=
  ⟨fun h => ⟨h.matches,h.swap.matches⟩,
    fun h => ⟨hv,h.2.represents (exchange_iso hv),h.1.represents hv⟩⟩

end
end Theory.HolographicCode
