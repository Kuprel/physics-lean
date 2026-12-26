import math.D3Occupations

/-!
# Removing one species from a symmetric brane sector

Separate out all copies of one specified charge r. The construction
records both gradings, the raw slot count and the physical charge.
It will be used once for the constant regulator and once for the
charge-one oscillator.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false

variable {N : ℕ} {P Q : Slot N → Prop} {r : Slot N}

structure Split (P Q : Slot N → Prop) (r : Slot N) : Prop where
  apart : ¬ Q r
  union : ∀ j, P j ↔ j = r ∨ Q j

namespace Split
variable (h : Split P Q r)

def pack (h : Split P Q r) (x : ℕ × Index Q) : Index P := by
  let f := fun j : Slot N => (if j = r then x.1 else 0) + x.2.2.val j
  refine ⟨∑ j, f j,⟨f,rfl⟩,?_⟩
  intro j hj
  apply (h.union j).mpr
  by_cases e : j = r
  · exact Or.inl e
  exact Or.inr (x.2.2.property j (by simpa [f,e] using (show 0 < f j from hj)))

theorem entry (x : ℕ × Index Q) (j : Slot N) :
    (h.pack x).2.val j = (if j = r then x.1 else 0) + x.2.2.val j := rfl

theorem marked (x : ℕ × Index Q) : (h.pack x).2.val r = x.1 := by
  rw [entry,ite_eq_left rfl,outside x.2 h.apart,add_zero]

theorem number (x : ℕ × Index Q) : (h.pack x).1 = x.1 + x.2.1 := by
  rw [← Pattern.total (h.pack x).2.val]
  simp_rw [entry]
  rw [Finset.sum_add_distrib,Pattern.total]
  simp

theorem weight (x : ℕ × Index Q) :
    indexDegree (h.pack x) = x.1*r.val + indexDegree x.2 := by
  unfold indexDegree degree
  simp_rw [entry,add_mul,ite_mul,zero_mul]
  rw [Finset.sum_add_distrib]
  simp

theorem pack_bijective : Function.Bijective h.pack := by
  constructor
  · intro x y e
    have d : x.1 = y.1 := by rw [← h.marked x,← h.marked y,e]
    refine Prod.ext d (index_ext _ _ fun j => ?_)
    have u : (h.pack x).2.val j = (h.pack y).2.val j := by rw [e]
    rw [entry,entry,d] at u
    exact Nat.add_left_cancel u
  intro a
  let f := fun j : Slot N => if j = r then 0 else a.2.val j
  have t : ∀ j, 0 < f j → Q j := by
    intro j d
    by_cases e : j = r
    · simp [f,e] at d
    rw [show f j = a.2.val j from ite_eq_right e] at d
    exact ((h.union j).mp (a.2.property j d)).resolve_left e
  let b : Index Q := ⟨∑ j, f j,⟨f,rfl⟩,t⟩
  refine ⟨(a.2.val r,b),index_ext _ _ fun j => ?_⟩
  rw [entry]
  change (if j = r then a.2.val r else 0) + f j = a.2.val j
  by_cases e : j = r <;> simp [f,e]

def split (h : Split P Q r) : Index P ≃ ℕ × Index Q :=
  (Equiv.ofBijective h.pack h.pack_bijective).symm

theorem back (a : Index P) : h.pack (h.split a) = a := h.split.symm_apply_apply a

theorem split_number (a : Index P) : a.1 = (h.split a).1 + (h.split a).2.1 :=
  (congrArg Sigma.fst (h.back a)).symm.trans (h.number _)

theorem split_weight (a : Index P) :
    indexDegree a = (h.split a).1*r.val + indexDegree (h.split a).2 :=
  (congrArg indexDegree (h.back a)).symm.trans (h.weight _)

end Split
end
end Theory.Giant
