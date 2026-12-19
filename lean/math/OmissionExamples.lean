import math.OperationModels

/-!
# Two and three recorded outcomes

Use probability vectors supported on single outcomes. A control may
permute the preparations, or be restricted to the identity. A test may
be any linear probability or only a constant on the preparation set.
-/
namespace Theory.OmissionExamples
noncomputable section
open Set ModelOperations OperationModels

abbrev Space := (ℝ × ℝ) × ℝ

def x : Space := ((1,0),0)
def y : Space := ((0,1),0)
def z : Space := ((0,0),1)

def two : Set Space := {x,y}
def three : Set Space := insert z two

def first : Module.Dual ℝ Space :=
  (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)

def last : Module.Dual ℝ Space := LinearMap.snd ℝ (ℝ × ℝ) ℝ

/-- Merge the last label with the first. -/
def merge : Module.End ℝ Space where
  toFun v := ((v.1.1 + v.2,v.1.2),0)
  map_add' := by intro v w; simp [add_add_add_comm]
  map_smul' := by intro a v; simp [mul_add]

def exchange : Module.End ℝ Space :=
  (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.prodMap LinearMap.id

theorem distinct : x ≠ y := fun h => one_ne_zero (congrArg first h)

theorem two_subset : two ⊆ three := subset_insert _ _

theorem face : {v ∈ three | last v = 0} = two := by
  ext v
  simp only [three,two,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨rfl|h,hz⟩
    · exact (one_ne_zero hz).elim
    · exact h
  · rintro (rfl|rfl) <;> simp [x,y,last]

theorem merged : ⇑merge '' three = two := by
  have i : merge x = x := by simp [merge,x]
  have j : merge y = y := by simp [merge,y]
  have k : merge z = x := by simp [merge,z,x]
  simp [three,two,image_insert_eq,i,j,k]

theorem exchanged : ⇑exchange '' two = two := by
  simp only [two,image_insert_eq,image_singleton,show exchange x = y from rfl,
    show exchange y = x from rfl,pair_comm]

theorem exchanged_three : ⇑exchange '' three = three := by
  rw [three,image_insert_eq,exchanged]
  rfl

/-- All these experiments have at least the constant binary tests.
Even in the unrestricted case only probability-valued tests occur. -/
def lab (S : Set Space) (full move : Bool) : Operations Space where
  states := S
  effects := {e | MapsTo e S (Icc 0 1) ∧
    (full = true ∨ ∀ u ∈ S, ∀ v ∈ S, e u = e v)}
  changes := if move then surjections S else ⊥
  onto := by
    intro f hf
    split at hf
    · exact hf
    · have : f = 1 := hf
      subst f
      exact image_id _
  valid _ h := h.1

theorem full_tests (S : Set Space) (move : Bool) : Full (lab S true move) :=
  fun _ h => ⟨h,.inl rfl⟩

theorem first_available (move : Bool) : first ∈ (lab three true move).effects := by
  apply full_tests
  rintro _ (rfl|rfl|rfl) <;> norm_num [first,x,y,z]

theorem last_available (move : Bool) : last ∈ (lab three true move).effects := by
  apply full_tests
  rintro _ (rfl|rfl|rfl) <;> norm_num [last,x,y,z]

end
end Theory.OmissionExamples
