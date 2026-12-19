import math.ControlComposition
import math.ClosedChanges
import math.LiftedInverses
import physics.OperationalConsequences
import physics.FiniteControls
import physics.NormalizedLaboratories

/-!
# Reducing the premises of finite reconstruction

A presentation by a group gives bit inverses. At any other level, closure
of the actual changes in finite coordinates suffices, since the experiments
already supply spanning states and bounded separating tests. These are
distinct uses of control data. Closure on the bit alone says nothing about
closure on the pair.
-/
namespace Theory
open Set StateCount QuantumTheory ModelOperations CompactDevices Axioms
noncomputable section

namespace Axioms
variable {F : ℕ → System.{0}} {O : Family F} {d : FiniteData F}

/-- All bit changes are represented, so the action of the inverse
group element is an allowed change on the same bit. -/
theorem ClosedControls.actual.inverse {G : Type*} [Group G] {m : Reconstruction.Measurements.{0} F}
    {ρ : G →* (m.Space →L[ℝ] m.Space)} (h : ClosedControls.actual m ρ) :
    Reversible (Reconstruction.observed m.D 2) :=
  PairTables.lift_inverses m.reduction.chart m.reduction.shape.2 ρ h.2

/-- Closure in the coordinates fixed by a finite basis. -/
def ClosedControls.devices {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : Operations V) : Prop :=
  A12 (chartAction (Apart.coords V) '' (D.changes : Set (Module.End ℝ V)))

theorem ClosedControls.devices.inverse {k : ℕ} (closed : ClosedControls.devices (O k))
    (h1 : WeightedPreparations O d) (h9 : WeightedTomography O d) : Reversible (O k) :=
  inverse_of_closed_tests (O k) (Apart.coords (F k).Space) (h1.spans k)
    (Apart.span_tests _ (h9.1 k)) closed

end Axioms

namespace TestExtension
variable {F : ℕ → System.{0}} (O : Family F)

/-- Specify just the embedding, test restriction and transformation
extension on each single omission. -/
def Embeddings : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (O (k+1)).states) → (∀ i, p i ∈ (O (k+1)).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (O (k+1)).states, ∑ i, p i y = 1) →
    ∃ j, OmissionFace (O k) (O (k+1)) (p 0) j ∧
      A17 (O k) (O (k+1)) j ∧ A18 (O k) (O (k+1)) j

/-- A19 for nested omissions includes the single omission being used.
It need only be stated once. -/
theorem embeddings_iff (nested : A19.finite O) : Embeddings O ↔ Subspaces O := by
  constructor
  · intro h k hk x p hx hp read sum
    obtain ⟨j,face,tests,extend⟩ := h k hk x p hx hp read sum
    exact ⟨j,face,tests,extend,A19.one_step nested k hk (p 0) j face extend⟩
  · intro h k hk x p hx hp read sum
    obtain ⟨j,face,tests,extend,_⟩ := h k hk x p hx hp read sum
    exact ⟨j,face,tests,extend⟩

end TestExtension
end
end Theory
