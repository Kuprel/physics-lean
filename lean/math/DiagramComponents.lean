import Mathlib
import math.Irreducible

/-!
# Disconnected diagrams in a connected-component basis

C indexes connected diagrams with fixed external labels. A graph up to
isomorphism is a finite multiset of these components. Degree counts all
vertices, including external insertions, so that a fixed list of external
slots just shifts the perturbative degree. Only finitely many component
types may occur below a degree bound. We allow infinitely many orders.
-/
namespace Theory.Diagrams.Components
noncomputable section
open scoped Classical

variable {C : Type*}
abbrev Counts (C : Type*) := C →₀ ℕ

structure Rules (C : Type*) where
  degree : C → ℕ
  positive : ∀ c, 0 < degree c
  finite : ∀ n, {c | degree c ≤ n}.Finite
  external : C → Prop
  amplitude : C → ℂ
  symmetry : C → ℕ
  nonzero : ∀ c, 0 < symmetry c

namespace Rules
variable (R : Rules C)

def order (d : Counts C) := d.sum (fun c k => R.degree c * k)

/-- Internal symmetries act independently on each copy, with the
additional permutation symmetry of identical copies. -/
def term (d : Counts C) :=
  d.prod (fun c k => R.amplitude c ^ k / ((R.symmetry c : ℂ)^k * k.factorial))

def visible (d : Counts C) := d.filter R.external
def bubbles (d : Counts C) := d.filter (fun c => ¬ R.external c)

theorem bounded (n : ℕ) (P : Counts C → Prop) :
    {d | R.order d = n ∧ P d}.Finite := by
  let B := (R.finite n).toFinset
  refine (Set.finite_Iic (Finsupp.indicator B (fun _ _ => n))).subset ?_
  intro d hd
  refine Finsupp.le_def.mpr fun c => ?_
  by_cases hc : d c = 0
  · rw [hc]; exact Nat.zero_le _
  have h : R.degree c * d c ≤ n := by
    rw [← hd.1]
    exact Finset.single_le_sum (f := fun i => R.degree i * d i)
      (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hc)
  have he := (Nat.le_mul_of_pos_right (R.degree c) (Nat.pos_of_ne_zero hc)).trans h
  have hb : c ∈ B := ((R.finite n).mem_toFinset).mpr he
  rw [Finsupp.indicator_of_mem hb]
  exact (Nat.le_mul_of_pos_left (d c) (R.positive c)).trans h

abbrev At (P : Counts C → Prop) (n : ℕ) := {d : Counts C // R.order d = n ∧ P d}

instance (P : Counts C → Prop) (n : ℕ) : Fintype (R.At P n) := (R.bounded n P).fintype

theorem split (d : Counts C) : R.visible d + R.bubbles d = d := by
  ext c
  simp [visible,bubbles]

theorem disjoint (d : Counts C) : Disjoint (R.visible d).support (R.bubbles d).support := by
  simp only [visible,bubbles,Finsupp.support_filter,Finset.disjoint_left,Finset.mem_filter]
  tauto

theorem order_split (d : Counts C) :
    R.order (R.visible d) + R.order (R.bubbles d) = R.order d := by
  rw [order,order,← Finsupp.sum_add_index_of_disjoint (R.disjoint d),R.split]
  rfl

theorem term_split (d : Counts C) :
    R.term (R.visible d) * R.term (R.bubbles d) = R.term d := by
  rw [term,term,← Finsupp.prod_add_index_of_disjoint (R.disjoint d),R.split]
  rfl
end Rules


end
end Theory.Diagrams.Components
