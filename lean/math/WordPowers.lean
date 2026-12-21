import math.AnalyticCriterion
import math.WordOperators

/-!
# Powers of a symmetric operator on the algebraic word domain

The endomorphism used for iteration is obtained from the graph.
No choice of independent words is needed. The domain stays algebraic
until the test for essential self-adjointness has been applied.
-/
namespace Theory.WordOperators
noncomputable section
set_option autoImplicit false
open Submodule CyclicIsometry AnalyticOrbit Complex
open scoped InnerProductSpace

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {f g : I → H}

def input (f : I → H) (i : I) : core f := ⟨f i,subset_span ⟨i,rfl⟩⟩

structure SymmetricCore (f g : I → H) : Prop where
  total : Total f
  pairing : tested f g g
  stable : ∀ i, g i ∈ core f

namespace SymmetricCore
variable (s : SymmetricCore f g)

def action : Module.End ℂ (core f) :=
  let j := Submodule.inclusion (domain f g).ge
  ((operator f g).toFun.comp j).codRestrict _ (fun y =>
    invariant s.total s.pairing s.stable (j y))

theorem acts (y : core f) : (y.val,(s.action y).val) ∈ pairs f g := by
  rw [← graph s.total s.pairing]
  exact (operator f g).mem_graph (Submodule.inclusion (domain f g).ge y)

theorem marked (i : I) : (s.action (input f i)).val = g i := by
  have a := s.acts (input f i)
  have b := label f g i
  rw [← graph s.total s.pairing] at a b
  exact (operator f g).mem_graph_snd_inj a b rfl

include s in
theorem symmetric : pairs f g ≤ (pairs f g).adjoint := by
  intro v h
  rw [mem_adjoint_iff]
  intro x y k
  exact sub_eq_zero.mpr (extend s.pairing k h)

def iterates (c : ℂ) (i : I) (n : ℕ) : H := (((c • s.action)^n) (input f i)).val

theorem orbit {c : ℂ} (e : c = Complex.I ∨ c = -Complex.I) (i : I) :
    Orbit (pairs f g) c (s.iterates c i) := by
  have p : -c * c = 1 := by rcases e with rfl|rfl <;> simp
  intro n
  rw [iterates,iterates,pow_succ',Module.End.mul_apply,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,smul_smul,p,one_smul]
  exact s.acts _

variable [CompleteSpace H]

include s in
theorem dense_first : Dense {x | ∃ y, (x,y) ∈ pairs f g} := by
  apply (dense s.total g).mono
  intro x h
  refine ⟨operator f g ⟨x,h⟩,?_⟩
  rw [← graph s.total s.pairing]
  exact (operator f g).mem_graph ⟨x,h⟩

theorem essential (b : ∀ c : ℂ, c = Complex.I ∨ c = -Complex.I → ∀ i,
    ∃ r : ℝ, 0 < r ∧ Regular r (s.iterates c i)) :
    IsSelfAdjoint (operator f g).closure := by
  apply AnalyticOrbit.essential (u := f) s.total s.dense_first s.symmetric
  intro c e i
  exact ⟨_,s.orbit e i,by rw [iterates,pow_zero]; rfl,b c e i⟩

end SymmetricCore
end
end Theory.WordOperators
