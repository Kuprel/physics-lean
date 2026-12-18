import math.IdentifiedSymmetries
import physics.FiniteQubit

namespace Theory
noncomputable section
open Matrix Set ModelOperations StateAutomorphisms KadisonWigner Axioms
open scoped ComplexOrder

namespace FiniteData
open MeasuredSymmetries StateCount QuantumTheory
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
open Laboratory Reconstruction ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
    (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
    {n : ℕ} (p : Fin n → (O 2).effects)
    (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
    (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
    (pairClosed : ClosedControls.devices (O 4)) (a2 : ∀ n, 1 ≤ n → A2 (O (ManyTables.size n)))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table (labs O d a1 a7 a8 a3 a9) hk (by decide) e f))
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (pairMotion : PairTransport O d)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables (labs O d a1 a7 a8 a3 a9)) O)
    (omissions : TestExtension.Embeddings O) (nested : A21.finite O)

include a4 a5 pairClosed a2 cells a10 bitMotion
  pairMotion a6 a12 omissions nested

/-- Before register reconstruction, classify every mixture-preserving
surjection on the original measured pair. All changes use the same chart.
This step requires neither register access nor the classification of gates. -/
theorem pair_automorphisms :
    ∃ C : (F 4).Space →ᵃ[ℝ] PairWigner.Mat,
      BijOn C (O 4).states (densities PairWigner.Index) ∧
      (∀ f, Symmetry (O 4) f → Classified (O 4) C f) ∧
      ∀ U, Uᴴ * U = 1 →
        (∃ f, Symmetry (O 4) f ∧ ∀ x ∈ (O 4).states, C (f x) = conjN U (C x)) ∧
        (∃ f, Symmetry (O 4) f ∧ ∀ x ∈ (O 4).states, C (f x) = conjN U (C x)ᵀ) := by
  obtain ⟨s,orig,_,K,J,_,_,hj,_⟩ := pair_trace_rule O d a1 a7 a8 a3 a9 p a4 a5
    pairClosed a2 cells a10 bitMotion a6 a12 omissions nested pairMotion
  let T := PairTables.pairTriple s.m.reduction.chart (Laboratory.pair s.m.L) K
  have states := (congrArg (fun R : Family F => (R 4).states) orig.symm).trans s.normalized_pair
  have ht : BijOn T (O 4).states (s.model.states K) := by
    apply (congrArg (fun S => BijOn T S (s.model.states K)) states).mpr
    exact ⟨fun x hx => ⟨x,hx,rfl⟩,PairTables.pairTriple_injOn _ _ _,Subset.rfl⟩
  have hj' : BijOn J (s.model.states K) TwoBits.qubitPairs :=
    ⟨fun _ hx => hj.subset ⟨_,hx,rfl⟩,J.injective.injOn,hj.symm.subset⟩
  let C := PairPauli.pairAffine.comp (J.toLinearMap.toAffineMap.comp T.toAffineMap)
  have chart : BijOn C (O 4).states (densities PairWigner.Index) :=
    pauli_chart.comp (hj'.comp ht)
  exact ⟨C,chart,fun _ => classify (mixture O d 4 a1) chart,
    fun _ => both_forms (mixture O d 4 a1) chart⟩

end FiniteData
end
end Theory
