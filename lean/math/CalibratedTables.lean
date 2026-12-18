import math.ConicReadings
import math.FiniteLaboratories
import math.JointProducts

/-!
# Recovering marginals from a bilinear table

All that is matched to the table is the joint yes–yes entry.
Marginal identities follow from the four binary probability bounds
and a certain event on each port. No factorization is assumed.
-/
namespace Theory.StateFromTests.Experiment
open Set
variable {S B J T U : Type*} (E : Experiment S B J T U)

theorem certain_right (z : J) (e : T) {f : U} (hf : E.bit (E.right z) f = 1) :
    E.both z e f = E.read (E.left z) e := by
  have no := (E.no z e f).2
  rw [hf] at no
  exact le_antisymm (E.yes z e f).2 (by linarith)

theorem certain_left (z : J) {e : T} (he : E.read (E.left z) e = 1) (f : U) :
    E.both z e f = E.bit (E.right z) f :=
  (WeightedTables.swap E).certain_right z f he
end Theory.StateFromTests.Experiment

namespace Theory.FiniteData
open StateCount QuantumTheory StateFromTests Products Set Apart
open scoped TensorProduct
noncomputable section

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F) {a b : ℕ}

/-- Normalized states and tests are indexed by their actual vectors and
linear functionals. This only fixes the meaning of the three readings. -/
structure Trial (a b : ℕ) where
  E : Experiment (O a).states (O b).states (O (a*b)).states (O a).effects (O b).effects
  first : ∀ x e, E.read x e = e.val x.val
  second : ∀ y f, E.bit y f = f.val y.val
  joint : ∀ z e f, E.both z e f = f.val (slice (d.table a b z.val) e.val)

/-- The first event leaves an unnormalized vector on the other side. -/
def forward (b : ℕ) (e : Module.Dual ℝ (F a).Space) :
    (F (a*b)).Space →ₗ[ℝ] (F b).Space where
  toFun z := slice (d.table a b z) e
  map_add' x y := by simp [slice]
  map_smul' t x := by simp [slice]

def backward (a : ℕ) (f : Module.Dual ℝ (F b).Space) :
    (F (a*b)).Space →ₗ[ℝ] (F a).Space where
  toFun z := slice (TensorProduct.comm ℝ _ _ (d.table a b z)) f
  map_add' x y := by simp [slice]
  map_smul' t x := by simp [slice]

namespace Trial
variable {O d} (t : Trial O d a b)

theorem joint_reverse (z : (O (a*b)).states) (e : (O a).effects) (f : (O b).effects) :
    t.E.both z e f = e.val (backward d a f.val z.val) :=
  (t.joint z e f).trans (JointProducts.read_swap _ _ _)

theorem marginal_left (ub : d.total b ∈ (O b).effects)
    (one : ∀ y ∈ (O b).states, d.total b y = 1)
    (z : (O (a*b)).states) (e : (O a).effects) :
    d.total b (forward d b e.val z.val) = e.val (t.E.left z).val := by
  let u : (O b).effects := ⟨_,ub⟩
  have certain : t.E.bit (t.E.right z) u = 1 :=
    (t.second _ u).trans (one _ (t.E.right z).property)
  exact (t.joint z e u).symm.trans ((t.E.certain_right z e certain).trans (t.first _ e))

theorem marginal_right (ua : d.total a ∈ (O a).effects)
    (one : ∀ x ∈ (O a).states, d.total a x = 1)
    (z : (O (a*b)).states) (f : (O b).effects) :
    d.total a (backward d a f.val z.val) = f.val (t.E.right z).val := by
  let u : (O a).effects := ⟨_,ua⟩
  have certain : t.E.read (t.E.left z) u = 1 :=
    (t.first _ u).trans (one _ (t.E.left z).property)
  exact (t.joint_reverse z u f).symm.trans ((t.E.certain_left z certain f).trans (t.second _ f))

theorem right_vector (ua : d.total a ∈ (O a).effects)
    (one : ∀ x ∈ (O a).states, d.total a x = 1)
    (sep : Separates (A := F b) (O b).effects) (z : (O (a*b)).states) :
    slice (d.table a b z.val) (d.total a) = (t.E.right z).val := by
  apply ConicReadings.ext_of_separates sep
  intro f hf
  exact (JointProducts.read_swap _ _ _).trans (t.marginal_right ua one z ⟨f,hf⟩)

/-- When the certain event is available, equal tensors give all three
sets of normalized readings, including both marginals. -/
theorem equal_readings (ua : d.total a ∈ (O a).effects) (ub : d.total b ∈ (O b).effects)
    (oa : ∀ x ∈ (O a).states, d.total a x = 1)
    (ob : ∀ y ∈ (O b).states, d.total b y = 1)
    {z w : (O (a*b)).states} (eq : d.table a b z.val = d.table a b w.val) :
    t.E.read (t.E.left z) = t.E.read (t.E.left w) ∧
    t.E.bit (t.E.right z) = t.E.bit (t.E.right w) ∧ t.E.both z = t.E.both w := by
  refine ⟨?_,?_,?_⟩
  · funext e
    rw [t.first,t.first,← t.marginal_left ub ob,← t.marginal_left ub ob]
    exact congrArg (fun p => d.total b (slice p e.val)) eq
  · funext f
    rw [t.second,t.second,← t.marginal_right ua oa,← t.marginal_right ua oa]
    exact congrArg (fun p => d.total a (slice (TensorProduct.comm ℝ _ _ p) f.val)) eq
  · funext e f
    rw [t.joint,t.joint,eq]

end Trial
end
end Theory.FiniteData
