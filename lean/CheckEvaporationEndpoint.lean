import FromAxioms.EvaporationReference
import FromAxioms.EvaporationTests
import UnsolvedTargets

/-!
Theorems about testing a proposed evaporation channel. The actual channel,
the time translations and the fate of the remnant still need to be derived.
-/

open Filter FromAxioms.EvaporationEndpoint FromAxioms.EvaporationScattering
open scoped Topology InnerProductSpace ComplexConjugate

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ι : Type} (b : HilbertBasis ι ℂ K)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    (remnant : H → ℝ) (Φ : H → H → K → K → ℂ)

theorem scattering_reference (hc : Channel Φ) :
    UnsolvedTargets.evaporationScattering U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧
      ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧ WithReference Φ V := by
  unfold UnsolvedTargets.evaporationScattering
  simp_rw [reference_iff hc]

theorem scattering_criterion [Nontrivial H] (hc : Channel Φ) :
    UnsolvedTargets.evaporationScattering U W remnant Φ ↔
      (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧ CompleteTrace b Φ ∧ Minors Φ ∧ Energy U W Φ :=
  criterion b U W remnant Φ hc

#print axioms scattering_reference
#print axioms FromAxioms.EvaporationRecords.Emission.projected_bound
#print axioms FromAxioms.EvaporationRecords.factor_joint
#print axioms scattering_iff_common
#print axioms FromAxioms.EvaporationRecords.Purity.deficit_le
#print axioms FromAxioms.EvaporationRecords.Purity.trace
#print axioms FromAxioms.EvaporationRecords.Purity.common
#print axioms scattering_iff_pure
#print axioms gap_controls_soft
#print axioms scattering_of_emission
#print axioms qubit_suffices
#print axioms scattering_criterion
#print axioms channel_of_limit
#print axioms scattering_limit
#print axioms windows_of_moment
#print axioms escaping_scatters
#print axioms escaping_limit
#print axioms escaping_fails_windows
