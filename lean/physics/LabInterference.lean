import math.LabInterference
import physics.TransitionMeter
import math.SpectralBounds

namespace Theory.LabInterference
open Matrix StateAutomorphisms ModelOperations QuantumTheory QuantumConsequences
  QubitFromModel KadisonWigner PremiseLinks
open scoped ComplexOrder
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem exists_port {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {S : Set V} {M : Model ρ S F H} {ops : Family F} (r : Rules M ops) :
    Nonempty (Port (ops 2)) := by
  have hs : basisP (0 : Fin 2) * basisP 0 = basisP 0 := by
    rw [basisP_eq,Matrix.single_mul_single_same,one_mul]
  obtain ⟨C,hC,f,hf,he⟩ := projection_reading r (by decide : 1 ≤ 2)
    (basisP_hermitian 0) hs
  refine ⟨⟨C,hC,f,hf,fun x hx => ?_⟩⟩
  rw [he _ hx,trace_mul_cycle,hs,basisP_eq,trace_single_mul,one_smul]
end
end Theory.LabInterference
