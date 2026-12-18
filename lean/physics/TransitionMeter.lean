import math.TransitionMeter
import physics.QuantumConsequences

namespace Theory.TransitionMeter
open Matrix StateCount QubitFromModel QuantumTheory ModelOperations StateAutomorphisms
  QuantumConsequences KadisonWigner Universal
noncomputable section

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {M : Model ρ S F H} {O : Family F}

theorem exists_meter (h : Rules M O) : Nonempty (Meter (O 2)) := by
  have hs : basisP (0 : Fin 2) * basisP 0 = basisP 0 := by
    rw [basisP_eq,Matrix.single_mul_single_same,one_mul]
  obtain ⟨C,hC,f,hf,he⟩ := projection_reading h (by decide : 1 ≤ 2)
    (basisP_hermitian 0) hs
  choose x hx eq using fun z => hC.states.surjOn (ketbra_mem (normalized z))
  exact ⟨⟨x,f,hx,hf,fun z => by rw [he _ (hx z),eq z,reading]⟩⟩
end
end Theory.TransitionMeter
