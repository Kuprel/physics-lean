import physics.ReducedLaboratories
import physics.FiniteSources

/-!
# From normalized probabilities to a finite reconstruction

The five weighted laws are consequences of the normalized experiments.
The remaining premises concern controls, available tests, subspaces and
the composition of systems. This step also checks that the reconstructed
reference bit uses the very same list of readings as the input experiment.
-/
namespace Theory
noncomputable section
open Set StateCount QuantumTheory Laboratory Reconstruction Axioms
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

namespace FiniteData.Normalized

variable {F : ℕ → System.{0}} {O : Family F} {d : FiniteData F}
  {n : ℕ} {p : Fin n → (O 2).effects} (D : Normalized O d p)

local notation "D₀" => devices O d D.weighted D.marginals D.ports D.frequencies D.determined
local notation "L₀" => labs O d D.weighted D.marginals D.ports D.frequencies D.determined
local notation "E₀" => comparison O d D.weighted D.marginals D.ports D.frequencies D.determined

/-- Identifying the normalized states preserves both the finite
separation test and sequential closure of the reference bit. -/
theorem comparison_laws : BitCoordinates E₀ p ∧ A6 E₀ p := by
  let r := D.trial 2 2 (by decide) (by decide)
  let e : (observed D₀ 2).states ≃ (O 2).states :=
    Equiv.setCongr (D.weighted 2).2.1.symm
  have eq (x : (observed D₀ 2).states) :
      StateFromTests.coords E₀ p x = StateFromTests.coords r.E p (e x) := by
    funext i
    exact (r.second (e x) (p i)).symm
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y h
    exact e.injective (D.bit.1 ((eq x).symm.trans (h.trans (eq y))))
  · letI : Nontrivial (O 2).states := D.bit.2
    exact e.symm.injective.nontrivial
  · have ran : range (StateFromTests.coords E₀ p) = range (StateFromTests.coords r.E p) := by
      ext v
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨e x,(eq x).symm⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨y,rfl⟩ := e.surjective x
        exact ⟨y,eq y⟩
    unfold A6
    rw [ran]
    exact D.closed

set_option maxHeartbeats 800000 in
/-- Use closure on the pair to derive inverse availability, and derive the
single-step restriction from the nested rule. All five weighted conditions
are supplied by the normalized data. -/
theorem finite_quantum_reconstruction
    (pairClosed : ClosedControls.devices (O 4)) (a2 : ∀ n, 1 ≤ n → A2 (O (ManyTables.size n)))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A3 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (grouping : ∀ k, 1 ≤ k → ∀ Q : CompleteReadouts.Complete (O k) k,
      Axioms.A3 (O k) Q.readings)
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (pairMotion : PairTransport O d)
    (a6 : BitCompleteness (O 2)) (a12 : IdleExtensions (tables L₀) O)
    (a13 : RegisterAction O d)
    (omissions : TestExtension.Embeddings O) (nested : A21.finite O) :
    (F 2).count = 4 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  exact FiniteData.finite_quantum_reconstruction O d D.weighted D.marginals D.ports
    D.frequencies D.determined p (And.left (comparison_laws D)) (And.right (comparison_laws D))
    pairClosed a2 cells
    grouping a10 bitMotion pairMotion a6 a12 a13 omissions nested

end FiniteData.Normalized
end
end Theory
