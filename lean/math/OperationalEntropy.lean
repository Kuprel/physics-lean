import math.SourceReconstruction
import math.RegisterRegion
import math.AreaCapacity
import math.EntropyTriangle
import math.Thermal

/-!
# Information bounds in a finite matrix representation

Fix a linear chart identifying a set of preparations and tests with the
finite matrix model. The same chart works for all inputs to a readout.
The existence of a chart for the physical experiments is proved separately.
-/
namespace Theory.OperationalEntropy
open Matrix StateCount Laboratory Symmetries BitCoords PairTables Reconstruction
  QuantumTheory ModelOperations StateAutomorphisms
  Shannon Entanglement Composite Universal MeasureTheory StrongSubadditivity
open scoped ComplexOrder Kronecker MatrixOrder
noncomputable section

variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def label (e : A ≃ Fin N) (X : M) := X.submatrix e e

omit [DecidableEq A] in
theorem labeled {X : M} (h : X ∈ densities (Fin N)) (e : A ≃ Fin N) :
    label e X ∈ densities A :=
  ⟨h.1.submatrix e, (trace_relabel e X).trans h.2⟩

section Tests
open StateEffects
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  {L : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

omit [DecidableEq A] in
theorem prepare_labeled (h : Identifies O L) (e : A ≃ Fin N)
    {Y : Matrix A A ℂ} (hy : Y ∈ densities A) :
    ∃ x ∈ O.states, label e (L x) = Y := by
  have hm : Y.submatrix e.symm e.symm ∈ densities (Fin N) :=
    ⟨hy.1.submatrix _, (trace_relabel e.symm Y).trans hy.2⟩
  obtain ⟨x,hx,hX⟩ := h.states.surjOn hm
  exact ⟨x,hx,by simp [label,hX,submatrix_submatrix]⟩

/-- Normalization can be inferred from observed probabilities. Even a
complete family of matrix tests is unnecessary as an extra input. -/
theorem normalized_iff (h : Identifies O L) {Y : Type*} [Fintype Y]
    {P : Y → M} {f : Y → Module.Dual ℝ V} (hp : ∀ i, (P i).PosSemidef)
    (law : ∀ i x, x ∈ O.states → f i x = (L x * P i).trace.re) :
    (∀ x ∈ O.states, ∑ i, f i x = 1) ↔ ∑ i, P i = 1 := by
  have read (x : V) (hx : x ∈ O.states) :
      ∑ i, f i x = ((∑ i, P i) * L x).trace.re := by
    simp_rw [fun i => law i x hx]
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, trace_mul_comm]
  constructor
  · intro norm
    apply (eq_iff_pure (posSemidef_sum _ (fun i _ => hp i)).isHermitian
      PosSemidef.one.isHermitian).mpr
    intro v hv
    obtain ⟨x,hx,e⟩ := h.states.surjOn (ketbra_mem hv)
    rw [one_mul, (ketbra_mem hv).2, Complex.one_re, ← e, ← read x hx, norm x hx]
  · intro total x hx
    rw [read x hx, total, one_mul, (h.states.mapsTo hx).2, Complex.one_re]

/-- Conversely to constructing tests from matrices, every normalized
family of allowed tests has a common POVM representation. -/
theorem measured (h : Identifies O L) {Y : Type*} [Fintype Y]
    (f : Y → Module.Dual ℝ V) (hf : ∀ i, f i ∈ O.effects)
    (norm : ∀ x ∈ O.states, ∑ i, f i x = 1) :
    ∃ P : Y → M, (∀ i, Effect (P i)) ∧ (∑ i, P i = 1) ∧
      ∀ i x, x ∈ O.states → f i x = (L x * P i).trace.re := by
  choose P hp he using fun i => h.effect _ (hf i)
  have read : ∀ i x, x ∈ O.states → f i x = (L x * P i).trace.re := by
    intro i x hx
    rw [he i x hx, trace_mul_comm]
    rfl
  exact ⟨P,hp,(normalized_iff h (fun i => (hp i).1) read).mp norm,read⟩

/-- One family of tests realizes the entire matrix measurement on every
preparation. The uniform distribution is the unique entropy maximizer. -/
theorem measurement (h : Identifies O L) {W : ℕ} (P : Fin W → M) (hP : ∀ i, Effect (P i))
    (total : ∑ i, P i = 1) :
    ∃ f : Fin W → Module.Dual ℝ V, (∀ i, f i ∈ O.effects) ∧
      (∀ i y, y ∈ O.states → f i y = (L y * P i).trace.re) ∧
      ∀ x ∈ O.states, (∀ i, 0 ≤ f i x) ∧ (∑ i, f i x) = 1 ∧ ∀ k : ℝ, 0 < k →
        shannon k (fun i => f i x) ≤ k * Real.log W ∧
        (shannon k (fun i => f i x) = k * Real.log W ↔ ∀ i, f i x = 1 / (W : ℝ)) := by
  choose f hf he using fun i => h.test _ (hP i)
  have eq : ∀ i y, y ∈ (O).states → f i y = (L y * P i).trace.re := by
    intro i y hy
    rw [he i y hy, trace_mul_comm]
    rfl
  refine ⟨f,hf,eq,fun x hx => ?_⟩
  have s := h.states.mapsTo hx
  have p := measurement_odds (L x) s.1 s.2 P (fun i => (hP i).1) total
  have pos : ∀ i, 0 ≤ f i x := fun i => (eq i x hx).symm ▸ p.1 i
  have one : ∑ i, f i x = 1 := by simp_rw [fun i => eq i x hx]; exact p.2
  refine ⟨pos,one,fun k hk => ?_⟩
  simpa using And.intro (shannon_le_log k (fun i => f i x) hk pos one)
    (shannon_eq_log_iff k (fun i => f i x) hk pos one)

/-- The maximum is achieved by a normalized code. Even if the tests are
only individually valid, no larger list can be perfectly separated. -/
theorem sharp_capacity (h : Identifies O L) :
    Nonempty (RegisterRegion.Code O N) ∧
    ∀ {W : ℕ} (a : Fin W → V), (∀ i, a i ∈ O.states) →
      ∀ f : Fin W → Module.Dual ℝ V, (∀ i, f i ∈ O.effects) →
        (∀ i, f i (a i) = 1) → (∀ i j, i ≠ j → f j (a i) = 0) → W ≤ N := by
  refine ⟨RegisterRegion.full h, ?_⟩
  intro W a ha f hf yes no
  choose P hp he using fun i => h.effect _ (hf i)
  have state := fun i => (h.states.mapsTo (ha i)).1
  have val (i j : Fin W) : (L (a i) * P j).trace = (f j (a i) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, he j _ (ha i), trace_mul_comm]
      rfl
    · exact (Capacity.trace_mul_posSemidef_nonneg _ _ (state i) (hp j).1).2
  exact Capacity.capacity_le_mixed (fun i => L (a i)) P state (fun i => (hp i).1)
    (fun i => by rw [val,yes,Complex.ofReal_one])
    (fun i j hij => by rw [val,no i j hij,Complex.ofReal_zero])
/-- A perfectly readable code need not use jointly normalized tests.
Its size is limited by both the state space and the entropy budget. -/
theorem perfect_count (h : Identifies O L) {W : ℕ} (hw : 0 < W)
    (a : Fin W → V) (ha : ∀ i, a i ∈ O.states)
    (f : Fin W → Module.Dual ℝ V) (hf : ∀ i, f i ∈ O.effects)
    (yes : ∀ i, f i (a i) = 1) (no : ∀ i j, i ≠ j → f j (a i) = 0)
    {b : ℝ} (cost : shannon 1 (fun j => ∑ i, 1 / (W : ℝ) * f j (a i)) ≤ b) :
    W ≤ N ∧ (W : ℝ) ≤ Real.exp b := by
  have eq := AreaCapacity.perfect_readout hw (fun i j => f j (a i)) yes no
  exact ⟨(sharp_capacity h).2 a ha f hf yes no, AreaCapacity.count_of_entropy_le (eq ▸ cost)⟩

open Real Fano

/-- Any prior, any finite output alphabet, and any decoder. The detector
can provide at most the smaller of its own output entropy and log N. -/
theorem noisy_information (h : Identifies O L) {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] (a : I → V) (ha : ∀ i, a i ∈ O.states)
    (f : Y → Module.Dual ℝ V) (hf : ∀ y, f y ∈ O.effects)
    (norm : ∀ x ∈ O.states, ∑ y, f y x = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (guess : Y → I) :
    let P := fun i y => f y (a i)
    shannon 1 p - qaryEntropy (Fintype.card I) (error p P guess) ≤ information p P ∧
      information p P ≤ min (log N) (shannon 1 (output p P)) := by
  classical
  intro P
  obtain ⟨E,he,total,eq⟩ := measured h f hf norm
  have state i := h.states.mapsTo (ha i)
  have read : P = fun i => Holevo.readout E (L (a i)) :=
    funext fun i => funext fun y => eq y (a i) (ha i)
  have pos (i : I) (y : Y) : 0 ≤ P i y := by
    rw [read]
    exact (Capacity.trace_mul_posSemidef_nonneg _ _ (state i).1 (he y).1).1
  have one : ∀ i, ∑ y, P i y = 1 := fun i => norm (a i) (ha i)
  refine ⟨Fano.lower hp ht pos one guess,le_min ?_ ?_⟩
  · rw [read]
    simpa only [Fintype.card_fin] using Holevo.information_le_log hp ht
      (fun i => (state i).1) (fun i => (state i).2) (fun y => (he y).1) total
  · exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i) (EntropySplitting.entropy_nonneg (pos i) (one i)))

/-- With uniform messages the correction is the sharp Fano penalty
h(ε) + ε log(W−1), including the zero-error endpoint. -/
theorem noisy_count (h : Identifies O L) {W : ℕ} (hw : 0 < W)
    {Y : Type*} [Fintype Y] (a : Fin W → V) (ha : ∀ i, a i ∈ O.states)
    (f : Y → Module.Dual ℝ V) (hf : ∀ y, f y ∈ O.effects)
    (norm : ∀ x ∈ O.states, ∑ y, f y x = 1) (guess : Y → Fin W) :
    let P := fun i y => f y (a i)
    let p := uniform (Fin W)
    log W - qaryEntropy W (error p P guess) ≤ min (log N) (shannon 1 (output p P)) := by
  have w : 0 < Fintype.card (Fin W) := by simpa using hw
  obtain ⟨l,u⟩ := noisy_information h a ha f hf norm _ uniform_nonneg (uniform_sum w) guess
  simpa only [uniform_value w,Fintype.card_fin] using l.trans u

end Tests

end
end Theory.OperationalEntropy
