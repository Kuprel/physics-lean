import FromAxioms.TransverseMeasure
import FromAxioms.PatchQNEC

/-!
# Local QNEC for a signed measure as second variation

Write the transverse Hessian as the difference of two finite measures.
Only the second differences along patch displacements are needed. The
diagonal density is obtained by differentiation, even in the presence
of singular off-diagonal terms.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeCorrelation WeylVacuum CutEntropy RelativeGraph MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace ClosedSubmodule

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G)
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {m : Measure X} [IsLocallyFiniteMeasure m]

theorem diagonal_qnec (v : VitaliFamily m)
    (μ ν : Measure (X × X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : States E) (ℏ : ℝ) (T : ℝ → X → ℝ) :
    ∀ᵐ z ∂m, ∀ (B : ℝ → Set X) (Q : ℝ → Product H G E) (k : ℝ → ℝ),
      Patches m z B → (∀ᶠ A in 𝓝[>] (0:ℝ), B A ∈ v.setsAt z) → ContinuousAt (T 0) z →
      (∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn (T 0) (B A) m ∧
        Continuous (flux m B T A) ∧
        (∃ u > 0, IntegrableOn (flux m B T A) (Ioi u) ∧
          IntegrableOn (fun t => t * flux m B T A t) (Ioi u)) ∧
        (∃ l < 0, Integrable ((graphs V R (Q A)).deficit x l) spectralMeasure)) →
      (∀ᶠ A in 𝓝[>] (0:ℝ), Tendsto (curvature (difference V R m B T Q x ℏ k A))
        (𝓝[>] 0) (𝓝 (μ.real (B A ×ˢ B A) - ν.real (B A ×ˢ B A)))) →
      diagonalDensity m μ z - diagonalDensity m ν z ≤ 2*π*T 0 z/ℏ := by
  filter_upwards [square_density v μ,square_density v ν] with z h g B Q k b s ht data d
  have t : Tendsto B (𝓝[>] 0) (v.filterAt z) :=
    v.tendsto_filterAt_iff.mpr ⟨s,fun ε he => b.shrink _ (Metric.closedBall_mem_nhds _ he)⟩
  refine of_upper (S₂:=fun A => μ.real (B A ×ˢ B A) - ν.real (B A ×ˢ B A))
    (fun _ hc => qnec V R Q x ℏ k b ht data hc) d ?_
  refine ((h.sub g).comp t).congr' ?_
  filter_upwards [b.area] with A ha
  simp only [Function.comp_apply,ha,sub_div]

end
end FromAxioms.NullPatch
