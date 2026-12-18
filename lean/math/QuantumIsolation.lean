import math.QuantumPinsker
import math.MutualDivergence
import math.ChannelDistance
import math.Entanglement

/-!
# Decoupling of a small-entropy quantum system

There is no chosen classical message here. Compare the joint state
with the product of its actual marginals. The estimate holds uniformly
over the outside reference, channels, and joint measurements.
-/
namespace Theory.QuantumIsolation
noncomputable section
open Matrix Composite Shannon ConditionalInformation Real TraceDistance Holevo
  ClassicalContinuity QuantumChannels
open scoped Kronecker ComplexOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {ρ : Matrix (A × B) (A × B) ℂ}

def separate (ρ : Matrix (A × B) (A × B) ℂ) := ptraceB ρ ⊗ₖ ptraceA ρ

theorem separate_pos (hp : ρ.PosSemidef) : (separate ρ).PosSemidef :=
  (ptraceB_posSemidef hp).kronecker (ptraceA_posSemidef hp)

omit [DecidableEq A] [DecidableEq B] in
theorem separate_trace (ht : ρ.trace = 1) : (separate ρ).trace = 1 := by
  rw [separate,trace_kronecker,ptraceB_trace,ptraceA_trace,ht,one_mul]

/-- The factor two allows the inside state to be entangled with
the outside. In a pure pair it is attained. -/
theorem information (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mutualInformation 1 ρ ≤ 2 * vonNeumann 1 (ptraceB ρ) := by
  unfold mutualInformation
  linarith only [(abs_le.mp (Entanglement.araki_lieb 1 one_pos hp ht)).1]

theorem correlation (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    2 * (distance hp (separate_pos hp))^2 ≤ mutualInformation 1 ρ := by
  have h := QuantumPinsker.pinsker hp (separate_pos hp) ht (separate_trace ht)
  exact EReal.coe_le_coe_iff.mp (h.trans_eq (MutualDivergence.identity hp))

theorem decoupling (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (distance hp (separate_pos hp))^2 ≤ vonNeumann 1 (ptraceB ρ) := by
  linarith only [correlation hp ht,information hp ht]

theorem test {M Y : Type*} [Fintype M] [DecidableEq M] [Fintype Y]
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix M M ℂ} (hc : IsChannel Φ)
    {E : Y → Matrix M M ℂ} (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) :
    (variation (readout E (Φ ρ)) (readout E (Φ (separate ρ))))^2 ≤
      vonNeumann 1 (ptraceB ρ) := by
  have k := contractive hc hp (separate_pos hp) ht (separate_trace ht)
  have a := readout_le (channel_pos hc hp) (channel_pos hc (separate_pos hp))
    ((hc.tp _).trans ht) ((hc.tp _).trans (separate_trace ht)) he hs
  exact (pow_le_pow_left₀ (variation_nonneg _ _) (a.trans k) 2).trans (decoupling hp ht)

end
end Theory.QuantumIsolation
