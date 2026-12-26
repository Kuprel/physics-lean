import math.PureReachability
import math.WeightedTables

/-!
# Calibration of a selected face

The omitted outcome and the embedding must refer to the same experiment.
Face identification determines the states and tests. Extension and
restriction determine the actions seen on that set. The mismatch calculation below
identifies which outcome has to be omitted for the shared bit face.
-/
namespace Theory.OperationalFaces
noncomputable section
open Set ModelOperations

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {L : Operations V} {R : Operations W} {p : Module.Dual ℝ W}
    {j : V →ₗ[ℝ] W}

def face (R : Operations W) (p : Module.Dual ℝ W) := {y ∈ R.states | p y = 0}

theorem stabilizes {f : Module.End ℝ W} {g : Module.End ℝ V} (hg : g ∈ L.changes)
    (eq : ∀ x ∈ L.states, f (j x) = j (g x)) :
    ⇑f '' (⇑j '' L.states) = ⇑j '' L.states := by
  rw [← image_comp, image_congr (show EqOn (⇑f ∘ ⇑j) (⇑j ∘ ⇑g) L.states from eq),
    image_comp,L.onto _ hg]

section Mismatch
open WeightedTables
variable {S B J T U : Type*} (E : StateFromTests.Experiment S B J T U)

def mismatch (e : T) (f : U) : Module.Dual ℝ (Joint T U) :=
  cell e f (true,false) + cell e f (false,true)

theorem shared {x : Joint T U} (hx : x ∈ cone (range (data E))) (e : T) (f : U) :
    mismatch e f x = 0 ↔ x (some e) none = x (some e) (some f) ∧
      x none (some f) = x (some e) (some f) := by
  change cell e f (true,false) x + cell e f (false,true) x = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg_left (nonnegative E hx e f _) (nonnegative E hx e f _)]
  exact and_congr sub_eq_zero sub_eq_zero
end Mismatch
end
end Theory.OperationalFaces
