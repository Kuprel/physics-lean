import math.FiniteLaboratories
import math.FiniteRecords
import math.MeasuredCircuits

/-!
# Limits of physical tests in the original finite laboratory

The reconstruction uses the approximation and discrimination clauses
of A12. Once the effects have been identified, convergence on a finite
basis of actual preparations suffices for an exact, unique limiting test.
-/
namespace Theory
noncomputable section
open Set Filter Topology StateCount ModelOperations QuantumTheory Laboratory
open Reconstruction OperationalProperties LaboratoryCalibration

namespace FiniteTests
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- Even without a proposed linear rule, limiting values on a basis
of physical preparations specify one available test on the whole span. -/
theorem basis_limit {ι : Type*} (b : Module.Basis ι ℝ V)
    (physical : ∀ i, b i ∈ O.states) (hc : IsCompact (readings O '' O.effects))
    (f : ℕ → Module.Dual ℝ V) (hf : ∀ n, f n ∈ O.effects) (p : ι → ℝ)
    (lim : ∀ i, Tendsto (fun n => f n (b i)) atTop (𝓝 (p i))) :
    ∃! e, e ∈ O.effects ∧ ∀ i, e (b i) = p i := by
  let project : (O.states → ℝ) → ι → ℝ := fun r i => r ⟨b i,physical i⟩
  have h := hc.image (show Continuous project from continuous_pi fun i => continuous_apply _)
  have conv : Tendsto (fun n => project (readings O (f n))) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr lim
  obtain ⟨_,⟨e,he,rfl⟩,eq⟩ := h.isClosed.mem_of_tendsto conv
    (Eventually.of_forall fun n => mem_image_of_mem _ (mem_image_of_mem _ (hf n)))
  have values : ∀ i, e (b i) = p i := congrFun eq
  exact ⟨e,⟨he,values⟩,fun g hg => b.ext fun i => (hg.2 i).trans (values i).symm⟩

/-- Completeness and both formulations of the old closure premise,
with a finite set of preparations on which limits can be checked. -/
structure Limits (S : StateCount.System) (O : Operations S.Space) : Prop where
  complete : EffectReadings.Complete O
  uniform : TestLimits O
  closed : BitTestLimits.ClosedTests O
  compact : IsCompact (readings O '' O.effects)
  mixtures : measurement_mixtures O
  finite : ∃ b : Module.Basis (Fin (Module.finrank ℝ S.Space)) ℝ S.Space,
    (∀ i, b i ∈ O.states) ∧
    ∀ f : ℕ → Module.Dual ℝ S.Space, (∀ n, f n ∈ O.effects) →
    ∀ p : Fin (Module.finrank ℝ S.Space) → ℝ,
      (∀ i, Tendsto (fun n => f n (b i)) atTop (𝓝 (p i))) →
      ∃! e, e ∈ O.effects ∧ ∀ i, e (b i) = p i

variable {S : StateCount.System} {R : Operations S.Space}

theorem of_identification {N : ℕ} (w : Apart.Weight S) (base : R.states = Apart.base w)
    {C : S.Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ} (identified : Identifies R C) :
    Limits S R := by
  have full : EffectReadings.Complete R := MeasuredCircuits.tests w base identified
  have compact := EffectReadings.compact R full
  have physical (i) : preparationBasis w i ∈ R.states := by
    rw [base]
    exact preparationBasis_mem w i
  exact ⟨full,fun e valid _ => full e valid,
    closed_tests R (by rw [base,WeightedReachability.base_spans]) compact,
    compact,EffectReadings.mixtures R full,
    preparationBasis w,physical,basis_limit R _ physical compact⟩
end FiniteTests
end
end Theory
