import FromAxioms.LaboratoryNames
import FromAxioms.FiniteTests
import FromAxioms.FiniteChannels
import FromAxioms.QuantumChanges
import FromAxioms.FiveGraph
import FromAxioms.Schumacher
import FromAxioms.ErasureCapacity
import FromAxioms.LindbladFlow
import FromAxioms.Adiabatic

/-!
# Information and dynamics in reconstructed finite laboratories

Use the original preparations throughout. A flag probability is read by a
test, correction recovers an input preparation uniquely, and a unitary
propagator is implemented by an available change. Channel and Hamiltonian
results concern the specified protocols in these coordinates.
-/
namespace FromAxioms
noncomputable section
open Set Filter Topology StateCount ModelOperations QuantumTheory SourceNode
open StateAutomorphisms QuantumChannels QuantumCode Matrix StateEffects KadisonWigner
open scoped ComplexOrder Kronecker

namespace FiniteData
-- One common finite source signature for all the applications.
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

local notation "modelAt" => finite_quantum_reconstruction O d a1 a4 a5 a6 a9 p distinct
  a7 a8 a2 a3 cells grouping a10 bitMotion pairMotion a12 a13 a14 omissions nested
local notation "lab" => labs O d a1 a4 a5 a6 a9

theorem separate_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (C : WeightedChart (F 2) S) (chart : A6.chart ((lab).tests 2).weight C) :
    ExactBitTests lab C :=
  external_chart_tests O d a1 a4 a5 a6 a9 p distinct a7 a8 a2 a3 cells grouping a10
    bitMotion pairMotion a12 a13 a14 omissions nested C (LaboratoryNames.weight_calibration chart)

/-- Local statistics determine the original preparation, in any product
labeling of a complete readout. -/
theorem laboratory_tomography (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C : (F (a*b)).Space →ₗ[ℝ] Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ,
      BijOn C (O (a*b)).states (densities (Fin a × Fin b)) ∧
      ∀ x ∈ (O (a*b)).states, ∀ y ∈ (O (a*b)).states,
        (∀ (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ),
          A.IsHermitian → B.IsHermitian →
          (C x * (A ⊗ₖ B)).trace = (C y * (A ⊗ₖ B)).trace) → x = y := by
  obtain ⟨L,hL⟩ := (modelAt).2 (a*b) (Nat.mul_pos ha hb)
  obtain ⟨C,hC,_⟩ := FiniteChannels.encoded hL finProdFinEquiv
  exact ⟨C,hC,fun _ hx _ hy eq => hC.injOn hx hy
    (Composite.states_fixed_by_local_statistics _ _ eq)⟩

open TwoBits PairTables QuantumReadings QuantumSystems QuantumCone BitCoords
  Universal SwapCnot
local notation "pairAction" => pairGroup blochChart (quantumTables 2 2)
  labels.toAffineEquiv QuantumSystems.model.inside action

/-- The witness applies to exactly the Bloch tables of the observed
four-level system, with the usual unitary action on those tables. -/
theorem pair_witness :
    ∃ C : (F 4).Space →ₗ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      BijOn C (O 4).states (densities (Fin 2 × Fin 2)) ∧
      let S := blochPair '' (C '' (O 4).states)
      Extends S (linearMaps pairAction) ∧ Reaches S pairAction := by
  obtain ⟨L,hL⟩ := (modelAt).2 4 (by decide)
  obtain ⟨C,hC,_⟩ := FiniteChannels.encoded hL (finProdFinEquiv (m := 2) (n := 2))
  refine ⟨C,hC,?_⟩
  rw [hC.image_eq]
  change Extends qubitPairs _ ∧ Reaches qubitPairs _
  rw [← QuantumSystems.pairStates_eq]
  exact QuantumChanges.quantum_pair_inputs

open QuantumCode.Five in
/-- An arbitrary error on one of five sites can be corrected by one
decoder. Injectivity on the laboratory states singles out the original input. -/
theorem correct_one_site :
    ∃ (C : (F 2).Space →ₗ[ℝ] Gate) (R : Decoder Word Bit), Identifies (O 2) C ∧
      IsChannel R ∧ ∀ i : Site, ∀ (ι : Type) [Fintype ι]
        (K : ι → Gate), (∑ j, (K j)ᴴ * K j = 1) →
        ∀ x ∈ (O 2).states, ∀ y ∈ (O 2).states,
          R (evolve (fun j => site i (K j)) (encode * C x * encodeᴴ)) = C y ↔ x = y := by
  obtain ⟨C,hC⟩ := (modelAt).2 2 (by decide)
  obtain ⟨R,hr,restore⟩ := corrects_one_qubit
  refine ⟨C,R,hC,hr,?_⟩
  intro i ι _ K hK x hx y hy
  rw [restore i ι K hK]
  exact hC.states.injOn.eq_iff hx hy

variable (N : ℕ) (hn : 1 ≤ N)
include hn
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- For an independent flag sampled from a fixed binary test, compute
the capacity using that very test's observed probability. -/
theorem erasure_capacity (x : (F N).Space) (hx : x ∈ (O N).states) :
    ∃ C : (F N).Space →ₗ[ℝ] Mat, Identifies (O N) C ∧
      ∀ E : Mat, Effect E → ∃ f ∈ (O N).effects, f x = odds E (C x) ∧
        IsGreatest {r | Erasure.Achieves (Fin N) (f x) r}
          (max 0 (1-2*f x) * Real.log N / Real.log 2) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C,hC⟩ := (modelAt).2 N hn
  refine ⟨C,hC,fun E hE => ?_⟩
  obtain ⟨f,hf,eq⟩ := hC.test E hE
  refine ⟨f,hf,eq x hx,?_⟩
  simpa using Erasure.quantum_capacity (Q := Fin N) ((O N).valid _ hf hx)

/-- One chart gives the direct and converse rates for all preparations. -/
theorem coding_threshold :
    ∃ C : (F N).Space →ₗ[ℝ] Mat, Identifies (O N) C ∧
      ∀ x ∈ (O N).states, ∀ r ε : ℝ, 0 < ε →
        (Shannon.vonNeumann 1 (C x) < r →
          ∀ᶠ l in atTop, ∃ f, Schumacher.attainable (C x) r l f ∧ 1 - ε < f) ∧
        (r < Shannon.vonNeumann 1 (C x) →
          ∀ᶠ l in atTop, ∀ f, Schumacher.attainable (C x) r l f → f < ε) := by
  obtain ⟨C,hC⟩ := (modelAt).2 N hn
  refine ⟨C,hC,fun x hx _ _ he => ?_⟩
  obtain ⟨pos,tr⟩ := hC.states.mapsTo hx
  exact ⟨fun hr => Schumacher.direct pos tr hr he,fun hr => Schumacher.strong_converse pos tr hr he⟩

section Dissipation
open scoped Matrix.Norms.Frobenius

/-- A channel semigroup has one generator, and each value at a
nonnegative time selects a unique output preparation in the same chart. -/
theorem laboratory_lindblad (f : ℝ → Lindblad.Op (Fin N)) (h : Lindblad.Semigroup f) :
    ∃ (C : (F N).Space →ₗ[ℝ] Mat) (L : Lindblad.Op (Fin N)),
      Identifies (O N) C ∧ Lindblad.GKSL L ∧
      ∀ t, 0 ≤ t → f t = NormedSpace.exp (t • L) ∧
        FiniteChannels.Realizations (f t).toLinearMap ∧
        ∀ x ∈ (O N).states, ∃! y, y ∈ (O N).states ∧ C y = f t (C x) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C,hC⟩ := (modelAt).2 N hn
  obtain ⟨L,form,flow⟩ := Lindblad.generator h
  refine ⟨C,L,hC,form,fun t ht => ⟨flow t ht,FiniteChannels.realizations (h.channel t ht),?_⟩⟩
  intro x hx
  obtain ⟨K,_,sum⟩ := (h.channel t ht).kraus
  obtain ⟨pos,tr⟩ := hC.states.mapsTo hx
  have valid : (f t) (C x) ∈ densities (Fin N) :=
    ⟨(sum (C x)).symm ▸ evolve_pos K pos,((h.channel t ht).tp (C x)).trans tr⟩
  obtain ⟨y,hy,eq⟩ := hC.states.surjOn valid
  exact ⟨y,⟨hy,eq⟩,fun z hz => hC.states.injOn hz.1 hy (hz.2.trans eq.symm)⟩

end Dissipation
section Driving
open scoped Matrix.Norms.L2Operator
open Dyson

/-- Each segment of the propagator is a laboratory change. The same
matrix gives its series, the composition rule and the truncation bound. -/
theorem driven_gates (H : ℝ → Mat) (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) :
    ∃ C : (F N).Space →ₗ[ℝ] Mat, Identifies (O N) C ∧
      let V := U (generator H)
      (∀ a b t, V b t * V a b = V a t) ∧
      ∀ a t, (∃ g ∈ (O N).changes, ∀ x ∈ (O N).states, C (g x) = conjN (V a t) (C x)) ∧
        HasSum (fun j => term (generator H) a j t) (V a t) ∧
        ∀ k : ℕ, ‖V a t - ∑ i ∈ Finset.range k, term (generator H) a i t‖ ≤
          ∑' i : ℕ, |mass H a t|^(i+k) / (i+k).factorial := by
  obtain ⟨C,hC⟩ := (modelAt).2 N hn
  have : NeZero N := ⟨by omega⟩
  obtain ⟨_,_,unit,comp,series⟩ := Dyson.propagator hc hh
  exact ⟨C,hC,comp,fun a t => ⟨hC.gate _ (unit a t).1.1,series a t⟩⟩

/-- The inverse-time estimate holds along gates in the same system.
Each runtime uses a common chart for the entire path. -/
theorem slow_gates [NeZero N] (H P : ℝ → Mat) (hc : ContDiff ℝ 2 H)
    (hh : ∀ s, IsSelfAdjoint (H s)) (hp : Continuous P) (proj : ∀ s, P s * P s = P s)
    (band : ∀ s, ∃ f : ℂ → ℂ, P s = cfc f (H s)) :
    ∃ (C : (F N).Space →ₗ[ℝ] Mat) (B : ℝ), Identifies (O N) C ∧
      ∀ R : ℝ, 0 < R → ∀ t ∈ Icc (0:ℝ) 1,
        ‖Adiabatic.leakage H P R t‖ ≤ B/R ∧
        ∃ g ∈ (O N).changes, ∀ x ∈ (O N).states,
          C (g x) = conjN (Adiabatic.evolution H R t) (C x) := by
  obtain ⟨C,hC⟩ := (modelAt).2 N hn
  obtain ⟨B,est⟩ := (Adiabatic.adiabatic hc hh hp proj band).1
  exact ⟨C,B,hC,fun R hR t ht => ⟨est R hR t ht,
    hC.gate _ (Adiabatic.unitary_evolution hc.continuous hh R t).1⟩⟩

end Driving

end FiniteData
end
end FromAxioms
