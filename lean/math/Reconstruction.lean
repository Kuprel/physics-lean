import math.Laboratory
import math.QuantumTheory

namespace Theory.Reconstruction
open StateCount Laboratory QuantumTheory
noncomputable section

/-- A monoid of linear maps acts on the weight-one preparations of these laboratories.
The effects are fixed by the tests already used in tomography. -/
structure Dynamics {F : ℕ → StateCount.System} {T : Laboratory.Tomography F} (L : Labs T) where
  changes : ∀ n, Submonoid (Module.End ℝ (F n).Space)
  onto : ∀ n, ∀ g ∈ changes n,
    ⇑g '' Apart.base (L.tests n).weight = Apart.base (L.tests n).weight

def observed {F : ℕ → StateCount.System} {T : Laboratory.Tomography F} {L : Labs T}
    (D : Dynamics L) : Family F := fun n =>
  { states := Apart.base (L.tests n).weight
    changes := D.changes n
    effects := (L.tests n).tests
    onto := D.onto n
    valid := fun f hf x hx =>
      ⟨(L.tests n).valid f hf x hx.1, ((L.tests n).upper hf hx.1).trans_eq hx.2⟩ }

/-- At every size the reconstructed preparations are precisely the normalized
members of the original cone, and the effects are the original tests. -/
theorem same_experiments {F : ℕ → StateCount.System} {T : Laboratory.Tomography F}
    {L : Labs T} (D : Dynamics L) (n : ℕ) :
    (observed D n).states = {x ∈ (F n).cone | (L.tests n).total x = 1} ∧
    (observed D n).effects = (L.tests n).tests := ⟨rfl,rfl⟩
end
end Theory.Reconstruction
