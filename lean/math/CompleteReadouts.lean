import math.ReconstructionInputs
import math.WeightedOmission

/-!
# Complete readouts before the dimension count

Each deterministic preparation picks out its own outcome, and the
readings sum to one on every state. Their diagonal matrix realizes
any complete readout in the same format as a register measurement.
-/
namespace Theory.CompleteReadouts
noncomputable section
open Set ModelOperations StateCount QuantumTheory

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {A : Operations V} {B : Operations W} {R : Operations Z} {a b : ℕ}

structure Complete (O : Operations V) (n : ℕ) where
  x : Fin n → V
  p : Fin n → Module.Dual ℝ V
  state : ∀ i, x i ∈ O.states
  test : ∀ i, p i ∈ O.effects
  exact_on : ∀ i j, p i (x j) = if i = j then 1 else 0
  total : ∀ y ∈ O.states, ∑ i, p i y = 1

/-- Encode the individual readings without assuming a Hilbert-space model. -/
def Complete.readings (Q : Complete A a) : V →ₗ[ℝ] Matrix (Fin a) (Fin a) ℂ where
  toFun x := Matrix.diagonal fun i => (Q.p i x : ℂ)
  map_add' x y := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,h]
  map_smul' r x := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,h,Complex.real_smul]

@[simp] theorem Complete.diagonal_re (Q : Complete A a) (x : V) (i : Fin a) :
    (Q.readings x i i).re = Q.p i x := by
  simp [Complete.readings]
end
end Theory.CompleteReadouts
