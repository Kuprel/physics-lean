import FromAxioms.FiniteSources
import FromAxioms.MeasuredCircuits
import FromAxioms.EffectReadings
import FromAxioms.OrderedLaboratories

/-!
# Limits of physical tests in the original finite laboratory

The reconstruction uses the approximation and discrimination clauses
of A12. Once the effects have been identified, convergence on a finite
basis of actual preparations suffices for an exact, unique limiting test.
-/
namespace FromAxioms
noncomputable section
open Set Filter Topology StateCount ModelOperations QuantumTheory Laboratory
open Reconstruction SourceNode LaboratoryCalibration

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

variable {F : ℕ → System} {T : Tomography F} {L : Labs T} {B : Operations (F 2).Space}

/-- Transfer the original tests to a separately calibrated chart. -/
theorem on_chart (D : Dynamics L) (same : observed D 2 = B)
    (a12 : A12 B) (h : Limits (F 2) B)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {K : Set X}
    (C : WeightedChart (F 2) K) (cal : Calibrated T L C) : ExactBitTests L C := by
  subst B
  exact exact_of_limits T L C D a12 h.uniform cal

/-- For a chart constructed from the readout, its normalization
and the image of the original states are already determined. -/
theorem measured (m : Measurements F) (same : observed m.D 2 = B)
    (a12 : A12 B) (h : Limits (F 2) B) :
    PartOnePremises.AllMeasurements m.reduction.states
      (OrderedLaboratories.measured B m.reduction.chart.coords) ∧
    ExactBitTests m.L m.reduction.chart := by
  subst B
  exact ⟨OrderedLaboratories.exact_bit_tests _ _ _ a12 h.closed m.reduction.image,
    on_chart m.D rfl a12 h _ m.calibrated⟩

end FiniteTests

namespace FiniteData
-- The three corollaries share the full dependent source signature.
-- Avoid a repeated scan of the expanded tables for unused section variables.
set_option linter.unusedSectionVars false
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
open Laboratory Reconstruction ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
    (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
    (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f))
    (grouping : A6.complete O)
    (a10 : A10.centered O (reference O d a1 a4 a5 a6 a9 p distinct a7 a8))
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (pairMotion : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → A11 (PairOperators.linear (s.model.changes K))
        (s.model.states K) (fun _ => ()))
    (a12 : A12 (O 2)) (a13 : A13.sites (tables (labs O d a1 a4 a5 a6 a9)) O)
    (a14 : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → ∀ J, PairGates.Orientation J →
        ⇑J '' s.model.states K = TwoBits.qubitPairs →
        A14 (tables s.m.L) (observed s.m.D)
          (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
          (s.model.changes K) J)
    (omissions : TestExtension.Subspaces O) (nested : A18.nested O)

include F O d a1 a4 a5 a6 a9 n p distinct a7 a8 a2 a3 cells grouping a10
  bitMotion pairMotion a12 a13 a14 omissions nested

/-- The test-limit assumption follows from A1 to A18 for the actual
laboratory at every positive finite size. Test closure is not a premise. -/
theorem test_limit_closure (N : ℕ) (hn : 1 ≤ N) : FiniteTests.Limits (F N) (O N) := by
  obtain ⟨C,h⟩ := (finite_quantum_reconstruction O d a1 a4 a5 a6 a9 p distinct a7 a8
    a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested).2 N hn
  exact FiniteTests.of_identification (weight O d a1 N) (a1 N).2.1 h

local notation "limits" => test_limit_closure O d a1 a4 a5 a6 a9 p distinct a7 a8
  a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested 2 (by decide)
local notation "refBit" => reference O d a1 a4 a5 a6 a9 p distinct a7 a8
local notation "lab" => labs O d a1 a4 a5 a6 a9

/-- An independently supplied chart can express the laboratory tests
when its unit agrees with the experimental weight. Only the chart
calibration is still needed in this formulation. -/
theorem external_chart_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S)
    (cal : Calibrated (tomography O d a9) lab C) : ExactBitTests lab C :=
  FiniteTests.on_chart (devices O d a1 a4 a5 a6 a9)
    (congrFun (same O d a1 a4 a5 a6 a9) 2) a12 limits C cal

/-- Construct the reduced chart from the original bit probabilities.
Every affine probability rule is an actual test in that same chart,
both as a measured pair of coefficients and as a weighted functional. -/
theorem exact_bit_tests :
    Nonempty (refBit).Reduction ∧ ∀ c : (refBit).Reduction,
      PartOnePremises.AllMeasurements c.states (OrderedLaboratories.measured (O 2) c.chart.coords) ∧
      ExactBitTests lab c.chart := by
  refine ⟨(refBit).exists_reduction,?_⟩
  intro c
  let m : Measurements F := ⟨refBit,c⟩
  exact FiniteTests.measured m (congrFun (same O d a1 a4 a5 a6 a9) 2) a12 limits

end FiniteData
end
end FromAxioms
