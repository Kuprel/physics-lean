import math.QuantumIsolation
import math.PetzMarkov

/-!
# How much correlation can remain at an entropy bound?

For any purification ABC, the Araki–Lieb deficit bounds the distance of
one of AC and BC to the product of its marginals. The choice of side works
for every subsequent channel and every detector. At the strong subadditivity
bound the missing part can be restored by acting on B alone.
-/

namespace Theory.Entanglement
noncomputable section
open Matrix Composite Shannon ConditionalInformation Universal TraceDistance
  QuantumIsolation QuantumChannels StrongSubadditivity Holevo ClassicalContinuity
open scoped ComplexOrder Kronecker

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] {ρ : Matrix (A × B) (A × B) ℂ}

theorem mutual_scale (k : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) :
    mutualInformation k ρ = k * mutualInformation 1 ρ := by
  unfold mutualInformation vonNeumann
  ring

theorem correlation_bound {k : ℝ} (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    2 * k * distance hp (separate_pos hp) ^ 2 ≤ mutualInformation k ρ := by
  rw [mutual_scale]
  linarith only [mul_le_mul_of_nonneg_left (correlation hp ht) hk]

/-- The trace distance distinguishes a correlated state from the product
of its marginals even after arbitrary joint processing. -/
theorem test_bound {M Y : Type*} [Fintype M] [DecidableEq M] [Fintype Y]
    {k : ℝ} (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix M M ℂ} (hc : IsChannel Φ)
    {E : Y → Matrix M M ℂ} (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1) :
    2 * k * variation (readout E (Φ ρ)) (readout E (Φ (separate ρ))) ^ 2 ≤
      mutualInformation k ρ := by
  have h := contractive hc hp (separate_pos hp) ht (separate_trace ht)
  have a := readout_le (channel_pos hc hp) (channel_pos hc (separate_pos hp))
    ((hc.tp _).trans ht) ((hc.tp _).trans (separate_trace ht)) he hs
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (a.trans h) 2)
    (by positivity)) (correlation_bound hk hp ht)
  exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)

/-- At least one reduced pair has small correlation with the purifying
system. The smaller information fixes a single side for all measurements. -/
theorem triangle_stability (ψ : (A × B) × C → ℂ) {k : ℝ} (hk : 0 ≤ k)
    (norm : star ψ ⬝ᵥ ψ = 1) (red : ptraceB (ketbra ψ ψ) = ρ) :
    let p := withEnvironment_pos ψ
    let q := withEnvironment_pos (swapInput ψ)
    2 * k * min (distance p (separate_pos p) ^ 2) (distance q (separate_pos q) ^ 2) ≤
      vonNeumann k ρ - |vonNeumann k (ptraceB ρ) - vonNeumann k (ptraceA ρ)| := by
  intro p q
  rw [triangle_gap ψ k red]
  have h : 0 ≤ 2 * k := by positivity
  exact le_min
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) h).trans
      (correlation_bound hk p (withEnvironment_trace ψ norm)))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) h).trans
      (correlation_bound hk q (withEnvironment_trace _ (swap_norm ψ norm))))

/-- The equality case of strong subadditivity in any positive entropy
units. The channel restores C without access to A. -/
theorem strong_eq_iff [Nonempty B] [Nonempty C] {k : ℝ} (hk : 0 < k)
    {X : Matrix (A × B × C) (A × B × C) ℂ} (hp : X.PosSemidef) :
    vonNeumann k X + vonNeumann k (ptraceB (ptraceA X)) =
        vonNeumann k (discardC X) + vonNeumann k (ptraceA X) ↔
      ∃ Φ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ,
        IsChannel Φ ∧ amplify Φ (discardC X) = X := by
  have h : conditionalMutualInformation k X = k * conditionalMutualInformation 1 X := by
    unfold conditionalMutualInformation vonNeumann
    ring
  rw [← Petz.markov_iff hp, eq_comm, ← sub_eq_zero]
  change conditionalMutualInformation k X = 0 ↔ _
  rw [h, mul_eq_zero, or_iff_right hk.ne']

end
end Theory.Entanglement
