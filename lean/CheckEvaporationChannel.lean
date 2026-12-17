import FromAxioms.EvaporationChannel
import FromAxioms.EvaporationVerdict

/-!
# The derived channel and its operational meaning

These results use the regulated emission operators and probability
tests. None requires a semiclassical approximation or a yes answer.
-/

open FromAxioms
open Filter EvaporationChannel EvaporationOrder EvaporationOperators EvaporationRecords
open EvaporationDensity
open scoped InnerProductSpace

namespace EvaporationChannelChecks

variable {H K R ι α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    [Fintype R] {J : α → Type} [∀ n, Fintype (J n)] {L : Filter α} [L.NeBot]
    {S : ∀ n, Emission H K (J n)} {b : HilbertBasis ι ℂ K}

/-- The linear map on the span of joint densities agrees with the
single-channel block formula and predicts all bounded measurements. -/
theorem joint (h : Tracked b L S) (ρ : traceClass (Joint R H)) (hr : State ρ.val) :
    let σ := amplified R h ρ
    State σ ∧ Observed L S ρ.val σ ∧ ∀ i j, ∃ hd : block ρ.val i j ∈ domain L S,
      Φ L S ⟨block ρ.val i j,hd⟩ = block σ i j := by
  have ht := amplified_blocks h ρ
  obtain ⟨ho,hs⟩ := (observed_iff h hr).mpr ht
  exact ⟨hs,ho,ht⟩

end EvaporationChannelChecks

#print axioms EvaporationChannelChecks.joint
#print axioms EvaporationDensity.State.decompose
#print axioms EvaporationDensity.State.expectation_independent
#print axioms EvaporationWeak.Weak.uniform
#print axioms EvaporationOperators.all_iff_matrix
#print axioms EvaporationOrder.Tracked.output
#print axioms EvaporationChannel.positive
#print axioms EvaporationChannel.complete
#print axioms EvaporationChannel.TensorIdentity.weak
#print axioms EvaporationChannel.TensorIdentity.positive
#print axioms EvaporationChannel.trace_preserved
#print axioms EvaporationChannel.action_entry
#print axioms EvaporationOrder.Certified.any_modes
#print axioms EvaporationChannel.amplified_trace
#print axioms EvaporationChannel.amplified_positive
#print axioms EvaporationBasis.any_basis
#print axioms EvaporationTests.recovery_tests
#print axioms EvaporationVerdict.obstruction
#print axioms EvaporationDeficit.controls
#print axioms EvaporationDeficit.witness
#print axioms EvaporationOrder.Certified.same_output
#print axioms EvaporationOrder.Certified.phase
#print axioms EvaporationOrder.Certified.order_independent
