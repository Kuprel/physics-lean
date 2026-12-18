import math.BitTestLimits
import math.WeightedTables

/-!
# Probability-one faces determined by omitting an outcome

The omission rule fixes the zero face of the specified omitted outcome. This gives
a unique sure-yes state for its complement if the embedded system has
one state. A square with a distinguished corner illustrates why that
conclusion does not extend to arbitrary tests just by using the same
embedding. This example satisfies the former sectorwise rule.
This argument is independent of control paths and register representations.
-/
namespace Theory.BitFaces
noncomputable section
open Set ModelOperations StateFromTests

/-- A singleton zero face is enough. No injectivity assumption on its parametrization is needed. -/
theorem unique_of_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : Operations V) (R : Operations W)
    (p e : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (image : ⇑j '' L.states = {x ∈ R.states | p x = 0})
    (single : L.states.Subsingleton) (complement : ∀ x ∈ R.states, p x = 1 - e x)
    {y : W} (hy : y ∈ R.states) (yes : e y = 1) :
    {x ∈ R.states | e x = 1} = {y} := by
  have eq : {x ∈ R.states | e x = 1} = ⇑j '' L.states := by
    rw [image]
    ext x
    refine and_congr_right fun hx => ?_
    rw [complement x hx,sub_eq_zero,eq_comm]
  refine Set.Subsingleton.eq_singleton_of_mem ?_ (show y ∈ {x ∈ R.states | e x = 1} from ⟨hy,yes⟩)
  rw [eq]
  exact single.image _

abbrev Plane := Fin 2 → ℝ
abbrev W := ℝ × Plane
def square := Icc (0 : Plane) 1

/-- Complete binary tests and only the identity control. -/
def full {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) : Operations V where
  states := K
  changes := ⊥
  effects := {f | MapsTo f K (Icc (0:ℝ) 1)}
  onto := by
    intro f hf
    rw [Submonoid.mem_bot] at hf
    subst f
    exact image_id _
  valid := fun _ h => h

def bit := full (({1} : Set ℝ) ×ˢ square)
def one := full ({1} : Set ℝ)

def test (i : Fin 2) : Module.Dual ℝ W :=
  (LinearMap.proj i : Module.Dual ℝ Plane).comp (LinearMap.snd ℝ ℝ Plane)

def omitTest : Module.Dual ℝ W := (1/2:ℝ) • (test 0 + test 1)
def corner : ℝ →ₗ[ℝ] W := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0

theorem test_valid (i : Fin 2) : test i ∈ bit.effects :=
  fun _ hx => ⟨hx.2.1 i,hx.2.2 i⟩

theorem omit_valid : omitTest ∈ bit.effects := by
  intro x hx
  change 1/2 * (x.2 0 + x.2 1) ∈ Icc (0:ℝ) 1
  have h (i) : x.2 i ∈ Icc (0:ℝ) 1 := ⟨hx.2.1 i,hx.2.2 i⟩
  constructor <;> linarith [(h 0).1,(h 0).2,(h 1).1,(h 1).2]

theorem edge :
    ∃ e ∈ bit.effects, (∃ x ∈ bit.states, e x = 0) ∧
      ∃ y ∈ bit.states, ∃ z ∈ bit.states, e y = 1 ∧ e z = 1 ∧ y ≠ z := by
  refine ⟨test 0,test_valid 0,⟨(1,0),⟨rfl,le_rfl,zero_le_one⟩,rfl⟩,
    (1,1),⟨rfl,zero_le_one,le_rfl⟩,(1,![1,0]),⟨rfl,?_,?_⟩,rfl,rfl,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro h
    exact one_ne_zero (congrArg (fun x : W => x.2 1) h)

def observe : Experiment Unit square square Unit (Fin 2) where
  left := fun _ => ()
  right := id
  read := fun _ _ => 1
  bit b := b.val
  both z _ := z.val
  probLeft := fun _ _ => ⟨zero_le_one,le_rfl⟩
  probBit := fun b i => ⟨b.property.1 i,b.property.2 i⟩
  yes := fun b _ i => ⟨b.property.1 i,b.property.2 i⟩
  no := fun _ _ _ => by simp

def controls : Unit →* (W →L[ℝ] W) := 1

def binary (e : Module.Dual ℝ W) : W →ₗ[ℝ] Matrix Bool Bool ℂ :=
  (Matrix.diagonalLinearMap Bool ℝ ℂ).comp (LinearMap.pi fun i =>
    (Algebra.linearMap ℝ ℂ).comp (if i then e else LinearMap.fst ℝ ℝ Plane - e))
end
end Theory.BitFaces
