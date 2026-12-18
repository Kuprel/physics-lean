import math.MeasuredCircuits
import physics.SourceReconstruction

namespace Theory.MeasuredCircuits
noncomputable section
open Set Matrix StateCount ModelOperations QuantumTheory Reconstruction
open StateAutomorphisms StateEffects KadisonWigner Axioms
open scoped ComplexOrder

variable {S : StateCount.System} {N : ℕ} {O : Operations S.Space}
local notation "M" => Matrix (Fin N) (Fin N) ℂ
variable {C : S.Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

theorem sequential (w : Apart.Weight S) (base : O.states = Apart.base w)
    (h : Identifies O C) : A2 O :=
  fun _ hg _ he => tests w base h _ fun _ hx => O.valid _ he (moves O hg hx)

variable {ι : Type*} (U : ι → Matrix (Fin N) (Fin N) ℂ)

variable {F : ℕ → System} {G H : Type*} [Group G] [Group H] (E : Experiments F G H)

local notation "R" => observed E.m.D N

/-- One identification at each positive size implements every finite
word and every following test in the original laboratory. -/
theorem run (hn : 1 ≤ N) :
    ∃ C : (F N).Space →ₗ[ℝ] M, Identifies R C ∧ Function.Injective C ∧ A2 R ∧
      ∀ (U : ι → M), (∀ i, (U i)ᴴ * U i = 1) → ∀ word : List ι,
      (∃! g : Module.End ℝ (F N).Space, g ∈ (R).changes ∧
        ∀ x ∈ (R).states, circuit U word (C x) = C (g x)) ∧
      ∀ e ∈ effects R C, ∃ d ∈ (R).effects, ∀ x ∈ (R).states,
        d x = e (circuit U word (C x)) := by
  obtain ⟨C,h⟩ := (Reconstruction.quantum_theory E).2 N hn
  let w := (E.m.L.tests N).weight
  have inj := MeasurementMixtures.faithful w (D := C) h.states
  have a2 := sequential w rfl h
  exact ⟨C,h,inj,a2,fun U unit word => LaboratoryCalibration.dynamics R C w rfl
    inj.injOn a2 _ (generators U h unit) _ (generated U word)⟩
end
end Theory.MeasuredCircuits
