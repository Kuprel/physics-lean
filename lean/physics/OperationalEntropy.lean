import math.BinaryCHSH
import math.MemoryRate
import physics.FiniteRecords

/-!
# Information and measurements in a reconstructed experiment

One coordinate map per size works for every preparation, measurement, partition and choice of entropy units below.
A partition is a product labeling of the matrix coordinates. Its parts are not proved to be separate laboratories.
All matrix estimates are proved independently in the mathematics library.
-/

namespace Theory.OperationalEntropy
open Matrix StateCount Laboratory Symmetries BitCoords PairTables Reconstruction
  QuantumTheory ModelOperations StateAutomorphisms
  Shannon Entanglement Composite Universal MeasureTheory StrongSubadditivity
  QuantumChannels QuantumIsolation TraceDistance ConditionalInformation
open scoped ComplexOrder Kronecker
noncomputable section

/-- The public reconstruction and all physical corollaries share one experiment. -/
abbrev Experiments := Reconstruction.Experiments

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H] (E : Experiments F G H)
  {N : ℕ} (hn : 1 ≤ N)
local notation "M" => Matrix (Fin N) (Fin N) ℂ
local notation "O" => observed E.m.D N

include hn in
theorem coordinates : Reconstructed (observed E.m.D) N :=
  (Reconstruction.quantum_theory E).2 N hn

/-- Choose coordinates before any state or experimental question is specified. -/
def matrixChart := Classical.choose (coordinates E hn)
local notation "C₀" => matrixChart E hn

theorem chart_ok : Identifies O C₀ := Classical.choose_spec (coordinates E hn)

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] in
theorem prepare (e : A ≃ Fin N) {Y : Matrix A A ℂ} (hy : Y ∈ densities A) :
    ∃ x ∈ (O).states, label e (C₀ x) = Y :=
  prepare_labeled (chart_ok E hn) e hy

variable (x : (F N).Space) (hx : x ∈ (observed E.m.D N).states)
include hx

theorem state : C₀ x ∈ densities (Fin N) := (chart_ok E hn).states.mapsTo hx

omit [DecidableEq A] in
theorem labeled_state (e : A ≃ Fin N) : label e (C₀ x) ∈ densities A :=
  labeled (state E hn x hx) e

/-- A purifying vector is itself realized by a preparation in the larger system. Its first marginal in the given product
labeling of the matrix coordinates is the input. Identity with two jointly prepared laboratories is not proved. -/
theorem purify :
    ∃ ψ : Fin N × Fin N → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ptraceB (ketbra ψ ψ) = C₀ x ∧
      ∃ y ∈ (observed E.m.D (N*N)).states,
        label finProdFinEquiv (matrixChart E (Nat.mul_pos hn hn) y) = ketbra ψ ψ := by
  have s := state E hn x hx
  obtain ⟨ψ,unit,eq⟩ := purification s.1 s.2
  exact ⟨ψ,unit,eq,prepare E (Nat.mul_pos hn hn) finProdFinEquiv (ketbra_mem unit)⟩
/-- The marginals use a product labeling of the matrix coordinates. Identity with two laboratories is not proved. -/
theorem subadditive (e : A × B ≃ Fin N) {k : ℝ} (hk : 0 < k) :
    let Y := label e (C₀ x)
    let hp := (labeled_state E hn x hx e).1
    vonNeumann k Y ≤ vonNeumann k (ptraceB Y) + vonNeumann k (ptraceA Y) ∧
    (vonNeumann k Y = vonNeumann k (ptraceB Y) + vonNeumann k (ptraceA Y) ↔
      Y = ptraceB Y ⊗ₖ ptraceA Y) ∧
    2 * k * distance hp (separate_pos hp) ^ 2 ≤ mutualInformation k Y := by
  have s := labeled_state E hn x hx e
  exact ⟨vonNeumann_subadd k hk s.1 s.2,vonNeumann_subadd_eq_iff k hk s.1 s.2,
    correlation_bound hk.le s.1 s.2⟩

/-- The same purification witnesses the exact gap, equality criterion and
distance estimate. The environment may be independent of either side. -/
theorem triangle (e : A × B ≃ Fin N) {k : ℝ} (hk : 0 < k) :
    let Y := label e (C₀ x)
    let d := |vonNeumann k (ptraceB Y) - vonNeumann k (ptraceA Y)|
    d ≤ vonNeumann k Y ∧
    ∃ ψ : (A × B) × (A × B) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ptraceB (ketbra ψ ψ) = Y ∧
      let p := withEnvironment_pos ψ
      let q := withEnvironment_pos (swapInput ψ)
      vonNeumann k Y - d = min (mutualInformation k (withEnvironment ψ))
        (mutualInformation k (withEnvironment (swapInput ψ))) ∧
      (d = vonNeumann k Y ↔ IndependentPair (withEnvironment ψ) ∨
        IndependentPair (withEnvironment (swapInput ψ))) ∧
      2 * k * min (distance p (separate_pos p) ^ 2) (distance q (separate_pos q) ^ 2) ≤
        vonNeumann k Y - d := by
  have s := labeled_state E hn x hx e
  obtain ⟨ψ,norm,red⟩ := purification s.1 s.2
  exact ⟨araki_lieb k hk s.1 s.2,ψ,norm,red,triangle_gap ψ k red,
    araki_lieb_eq_iff ψ k hk norm red,triangle_stability ψ hk.le norm red⟩

theorem strong (e : A × B × C ≃ Fin N) {k : ℝ} (hk : 0 ≤ k) :
    let Y := label e (C₀ x)
    let l := vonNeumann k Y + vonNeumann k (ptraceB (ptraceA Y))
    let r := vonNeumann k (discardC Y) + vonNeumann k (ptraceA Y)
    l ≤ r ∧ (0 < k → (l = r ↔
      ∃ Φ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ,
        IsChannel Φ ∧ amplify Φ (discardC Y) = Y)) := by
  let _ : Nonempty B := ⟨(e.symm ⟨0,hn⟩).2.1⟩
  let _ : Nonempty C := ⟨(e.symm ⟨0,hn⟩).2.2⟩
  have s := labeled_state E hn x hx e
  exact ⟨strong_subadditivity k hk s.1,fun pos => strong_eq_iff pos s.1⟩

theorem conditional (e : A × B ≃ Fin N) (k : ℝ) :
    let Y := label e (C₀ x)
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      vonNeumann k (ptraceA Y) - vonNeumann k Y = k * ∫ t in (0 : ℝ)..1, f t ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsGreatest (Set.range
        (quadraticTest Y ((1 : Matrix A A ℂ) ⊗ₖ ptraceA Y) t)) (t * f t) :=
  conditional_entropy_variational k (labeled_state E hn x hx e).1

open BellInformation in
/-- A single chart gives both the quantum bound and the information
required for any observed violation, even for unsharp settings. -/
theorem chsh (e : A × B ≃ Fin N) {a b : Matrix A A ℂ} {u v : Matrix B B ℂ}
    (ha : Binary a) (hb : Binary b) (hu : Binary u) (hv : Binary v) :
    let Y := label e (C₀ x)
    let X := settings a b u v
    |(Y * X).trace.re| ≤ 2 * √2 ∧ (Y * X).trace.im = 0 ∧
    excess Y X ^ 2 ≤ 16 * mutualInformation 1 Y ∧
    excess Y X ^ 2 ≤ 16 * (shannon 1 (Dephasing.populations Y) - vonNeumann 1 Y) := by
  have s := labeled_state E hn x hx e
  obtain ⟨bound,real⟩ := quantum ha hb hu hv s.1 s.2
  exact ⟨bound,real,BellInformation.information ha hb hu hv s.1 s.2,
    coherence ha hb hu hv s.1 s.2⟩

omit hx in
/-- One preparation works for every entropy scale. -/
theorem pure (e : A × B ≃ Fin N) (ψ : A × B → ℂ) (unit : star ψ ⬝ᵥ ψ = 1) :
    ∃ y ∈ (O).states, label e (C₀ y) = ketbra ψ ψ ∧ ∀ k : ℝ,
      vonNeumann k (ptraceB (label e (C₀ y))) = vonNeumann k (ptraceA (label e (C₀ y))) := by
  obtain ⟨y,hy,eq⟩ := prepare E hn e (ketbra_mem unit)
  exact ⟨y,hy,eq,fun k => by rw [eq]; exact pure_reduced_entropy k ψ⟩

omit hx in
open StateEffects in
/-- The observed tests reproduce all Born probabilities in a single chart. -/
theorem readout {W : ℕ} (P : Fin W → M) (hP : ∀ i, Effect (P i))
    (total : ∑ i, P i = 1) :
    ∃ f : Fin W → Module.Dual ℝ (F N).Space, (∀ i, f i ∈ (O).effects) ∧
      (∀ i y, y ∈ (O).states → f i y = (C₀ y * P i).trace.re) ∧
      ∀ x ∈ (O).states, (∀ i, 0 ≤ f i x) ∧ (∑ i, f i x) = 1 ∧ ∀ k : ℝ, 0 < k →
        shannon k (fun i => f i x) ≤ k * Real.log W ∧
        (shannon k (fun i => f i x) = k * Real.log W ↔ ∀ i, f i x = 1 / (W : ℝ)) :=
  measurement (chart_ok E hn) P hP total

omit hx in
include hn in
/-- One N-outcome test achieves the optimum even against decoders with
more outcomes. Individually valid tests already obey the perfect bound. -/
theorem capacity : Nonempty (RegisterRegion.Code O N) ∧
    (∀ {W : ℕ} (a : Fin W → (F N).Space), (∀ i, a i ∈ (O).states) →
      ∀ f : Fin W → Module.Dual ℝ (F N).Space, (∀ i, f i ∈ (O).effects) →
        (∀ i, f i (a i) = 1) → (∀ i j, i ≠ j → f j (a i) = 0) → W ≤ N) ∧
    ∀ W : ℕ, 0 < W →
      let best : ℝ := (min N W : ℕ) / (W : ℝ)
      (∃ r : MessagePacking.Reader O (Fin W) (Fin N), r.success (Fano.uniform _) = best) ∧
      ∀ {Y : Type*} [Fintype Y], ∀ r : MessagePacking.Reader O (Fin W) Y,
        r.success (Fano.uniform _) ≤ best := by
  obtain ⟨full,upper⟩ := sharp_capacity (chart_ok E hn)
  exact ⟨full,@upper,fun _ hw => MessagePacking.uniform (chart_ok E hn) hn hw⟩

omit hx in
include hn in
theorem count {W : ℕ} (hw : 0 < W) (a : Fin W → (F N).Space) (ha : ∀ i, a i ∈ (O).states)
    (f : Fin W → Module.Dual ℝ (F N).Space) (hf : ∀ i, f i ∈ (O).effects)
    (yes : ∀ i, f i (a i) = 1) (no : ∀ i j, i ≠ j → f j (a i) = 0)
    {b : ℝ} (cost : shannon 1 (fun j => ∑ i, 1 / (W : ℝ) * f j (a i)) ≤ b) :
    W ≤ N ∧ (W : ℝ) ≤ Real.exp b :=
  perfect_count (chart_ok E hn) hw a ha f hf yes no cost

omit hx in
include hn in
theorem decoding {W : ℕ} (hw : 0 < W) {Y : Type*} [Fintype Y]
    (r : MessagePacking.Reader O (Fin W) Y) :
    let p := Fano.uniform (Fin W)
    let P := fun i y => r.read y (r.prepare i)
    let ε := Fano.error p P r.guess
    (1 - ε) * W ≤ N ∧ Real.log W - Real.qaryEntropy W ε ≤
      min (Real.log N) (shannon 1 (Fano.output p P)) :=
  MessagePacking.budgets (chart_ok E hn) hn hw r

omit hx in
/-- The threshold is in nats per independent input letter, for a detector with one outcome per memory level. -/
theorem memory_rate {D : Type} [Fintype D] [DecidableEq D] {p : D → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    IsGLB {R : ℝ | 0 ≤ R ∧
      ∃ r : ∀ n, MessagePacking.Reader (observed E.m.D (MessagePacking.size R n))
        (Schumacher.Word D n) (Fin (MessagePacking.size R n)),
      Filter.Tendsto (fun n => (r n).success (Schumacher.prob p)) Filter.atTop (nhds 1)}
      (shannon 1 p) :=
  MessagePacking.threshold (fun _ h => coordinates E h) hp hs

omit hx in
open StateEffects Thermal RelativeEntropy in
/-- The observed probabilities belong to the specified readout. The choice
of chart and tests works for all preparations, energies and temperatures.
The diagonal output is the unique least-cost encoding of these probabilities
relative to the Gibbs state on the outcome labels. -/
theorem gibbs_bound {W : ℕ} [NeZero W] (P : Fin W → M) (hP : ∀ i, Effect (P i))
    (total : ∑ i, P i = 1) :
    ∃ f : Fin W → Module.Dual ℝ (F N).Space, (∀ i, f i ∈ (O).effects) ∧
      (∀ i y, y ∈ (O).states → f i y = (C₀ y * P i).trace.re) ∧
      ∀ a ∈ (O).states, (∀ i, 0 ≤ f i a) ∧ (∑ i, f i a) = 1 ∧
      ∀ (energy : Fin W → ℝ) (k T : ℝ), 0 < k → 0 < T →
        let p := fun i => f i a
        let q := gibbs energy k T
        2*k*T * ClassicalContinuity.variation p q ^ 2 ≤
          meanEnergy energy p - meanEnergy energy q - T * (shannon k p - shannon k q) ∧
        (T * (shannon k p - shannon k q) ≤ meanEnergy energy p - meanEnergy energy q ∧
         (T * (shannon k p - shannon k q) = meanEnergy energy p - meanEnergy energy q ↔ p = q)) ∧
        (meanEnergy energy p = meanEnergy energy q →
          shannon k p ≤ shannon k q ∧ (shannon k p = shannon k q ↔ p = q)) ∧
        let cost : EReal := ↑((meanEnergy energy p - meanEnergy energy q -
          T * (shannon k p - shannon k q)) / (k*T))
        IsLeast {d : EReal | ∃ Y : Matrix (Fin W) (Fin W) ℂ, Y.PosSemidef ∧ Y.trace = 1 ∧
          Dephasing.populations Y = p ∧ relativeEntropy Y (density energy k T) = d} cost ∧
        ∀ Y : Matrix (Fin W) (Fin W) ℂ, Y.PosSemidef → Y.trace = 1 →
          Dephasing.populations Y = p →
          (relativeEntropy Y (density energy k T) = cost ↔ Y = diagR p) := by
  obtain ⟨f,hf,eq,law⟩ := readout E hn P hP total
  refine ⟨f,hf,eq,fun a ha => ?_⟩
  obtain ⟨pos,one,_⟩ := law a ha
  exact ⟨pos,one,fun energy k T hk ht =>
    ⟨gibbs_stability energy _ hk ht pos one,
      gibbs_energy_bound energy _ hk ht pos one, gibbs_max_entropy energy _ hk ht pos one,
      Dephasing.readout_minimum energy _ hk ht pos one⟩⟩

open Thermal in
/-- Measuring only the energy distribution does not determine the full
state. Both population errors and off-diagonal terms have a cost. -/
theorem quantum_cost (energy : Fin N → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T) :
    let hp := (state E hn x hx).1
    let p := Dephasing.populations (C₀ x)
    let q := gibbs energy k T
    2*k*T * (distance hp (Dephasing.positive hp) ^ 2 +
      ClassicalContinuity.variation p q ^ 2) ≤ meanEnergy energy p - meanEnergy energy q -
        T * (vonNeumann k (C₀ x) - vonNeumann k (density energy k T)) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  exact Dephasing.joint_stability energy hk ht (state E hn x hx).1 (state E hn x hx).2

end
end Theory.OperationalEntropy
