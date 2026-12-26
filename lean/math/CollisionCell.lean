import math.ChannelReadings

/-!
# Momentum exchange and the species in a gravitational channel

A calibrated deflection constrains the two species on that link. It says
nothing about the relative strengths of two isolated groups. Keep the same
collision relation for the impulse measurements and the soft-emission tests.
-/
namespace Theory
noncomputable section
open PhysicalConsequences ChannelReadings Filter Set Topology
variable {ι : Type*} {meet : ι → ι → Prop}

namespace CollisionCell

open scoped Classical

/-- A finite record of signed transverse impulses. The amount is
subtracted at the first species and added at the second. -/
structure Run (ι : Type*) where
  n : ℕ
  left : Fin n → ι
  right : Fin n → ι
  amount : Fin n → ℝ

namespace Run

variable (r : Run ι)

/-- A zero entry is allowed for a slot with no transfer. -/
def allowed (meet : ι → ι → Prop) : Prop :=
  ∀ k, r.amount k ≠ 0 → meet (r.left k) (r.right k)

def active (a : ι) : Finset ι :=
  insert a ((Finset.univ.image r.left) ∪ (Finset.univ.image r.right))

/-- Final signed momentum per species after injecting one unit at a. -/
def out (a i : ι) : ℝ :=
  (if a = i then 1 else 0) +
    ∑ k, ((if r.right k = i then r.amount k else 0) -
      (if r.left k = i then r.amount k else 0))

/-- Any weight constant across each collision gives a conserved moment,
even with extra species in the readout and transfers of either sign. -/
theorem conserved (valid : r.allowed meet) (w : ι → ℝ)
    (same : ∀ i j, meet i j → w i = w j)
    {a : ι} {s : Finset ι} (big : r.active a ⊆ s) :
    ∑ i ∈ s, w i * r.out a i = w a := by
  have ha : a ∈ s := big (by simp [active])
  have hl (k : Fin r.n) : r.left k ∈ s :=
    big (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hr (k : Fin r.n) : r.right k ∈ s :=
    big (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  simp only [out,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := Finset.univ)]
  have zero (k : Fin r.n) : ∑ i ∈ s, w i *
      ((if r.right k = i then r.amount k else 0) -
       (if r.left k = i then r.amount k else 0)) = 0 := by
    by_cases h : r.amount k = 0
    · simp [h]
    · simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
        Finset.sum_ite_eq,hl k,hr k,ite_true]
      rw [same _ _ (valid k h),sub_self]
  simp [zero,mul_ite,ha]

/-- An error bound on species momenta also bounds any signed readout
whose weights have magnitude at most one. -/
theorem estimate (valid : r.allowed meet) (w : ι → ℝ)
    (same : ∀ i j, meet i j → w i = w j) (hw : ∀ i, |w i| ≤ 1)
    {a : ι} {s : Finset ι} (big : r.active a ⊆ s) (v : ι → ℝ) :
    |w a - ∑ i ∈ s, w i * v i| ≤ ∑ i ∈ s, |r.out a i - v i| := by
  calc
    _ = |∑ i ∈ s, w i * (r.out a i - v i)| := by
      simp only [mul_sub,Finset.sum_sub_distrib,r.conserved valid w same big]
    _ ≤ ∑ i ∈ s, |w i * (r.out a i - v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw i)
end Run

/-- Two initial species outside one another's collision component
give final readings separated by at least two units in total absolute
difference. Only the finite set of active species is needed. -/
theorem separated {a b : ι} {r t : Run ι} (hr : r.allowed meet)
    (ht : t.allowed meet) (gap : ¬ Relation.EqvGen meet a b) :
    2 ≤ ∑ i ∈ r.active a ∪ t.active b, |r.out a i - t.out b i| := by
  let w (i : ι) : ℝ := if Relation.EqvGen meet a i then 1 else -1
  have same (i j : ι) (e : meet i j) : w i = w j := by
    have iff : Relation.EqvGen meet a i ↔ Relation.EqvGen meet a j :=
      ⟨fun h => .trans _ _ _ h (.rel _ _ e),
        fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ e))⟩
    simp only [w,iff]
  have hw (i) : |w i| ≤ 1 := by unfold w; split <;> norm_num
  have cmp := r.estimate hr w same hw (a := a)
    (Finset.subset_union_left (s₂ := t.active b)) (t.out b)
  rw [t.conserved ht w same Finset.subset_union_right] at cmp
  norm_num [w,gap,Relation.EqvGen.refl] at cmp
  exact cmp

/-- One experimental record lists the binary transfers and a separate
final readout of the transverse momenta, indexed by species. -/
structure Reading (ι : Type*) where
  run : Run ι
  final : ι → ℝ
end CollisionCell

open CollisionCell

namespace CollisionCell
open scoped Classical
variable {cell : ι → Set (Reading ι)}

section Three

/-- Species 0 and 2 exchange momentum only through species 1. -/
def neighbor (i j : Fin 3) : Prop := i ≠ j ∧ (i = 1 ∨ j = 1)

def sample (a : Fin 3) : Reading (Fin 3) where
  run := ⟨2,![0,1],![1,2],![(if a = 0 then 1 else 0) - 1/3,
    1/3 - (if a = 2 then 1 else 0)]⟩
  final := fun _ => 1/3
end Three

section Separated

/-- Two disjoint pairs. Every species has a distinct collision partner. -/
def pairs (i j : Bool × Bool) : Prop := i.1 = j.1 ∧ i.2 ≠ j.2

def strength (i : Bool × Bool) : ℝ := if i.1 then 1 else 2
end Separated
end CollisionCell
end
end Theory
