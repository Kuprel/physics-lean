import math.SourceReconstruction
import math.RegisterRegion
import math.StrongSubadditivity
import math.Entanglement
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
open scoped ComplexOrder Kronecker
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
end Tests

end
end Theory.OperationalEntropy
