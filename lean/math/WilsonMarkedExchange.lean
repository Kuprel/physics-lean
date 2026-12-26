import math.WilsonExchange

/-!
# Cancellation of a marked pair across a separating cut

The exchanged identity is polynomial in the activities and their
marked coefficients. It is valid for signed or complex activities
and allows zeros.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}


variable {L : Type*} [CommSemiring L] {P : Set I} {f g u v : I → L}

def marked (b : Finset I) (f u : I → L) :=
  ∑ i ∈ b, u i * ∏ j ∈ b.erase i, f j

section
omit [DecidableEq X]

omit [DecidableEq I] in
theorem halves_disjoint (P : Set I) (b c : Finset I) :
    Disjoint (b.filter (· ∉ P)) (c.filter (· ∈ P)) := by
  exact disjoint_left.mpr (fun _ h q => (mem_filter.mp h).2 (mem_filter.mp q).2)

theorem product_swap (P : Set I) (b c : Finset I) (f : I → L) :
    (∏ j ∈ swapIn P b c, f j) =
      (∏ j ∈ b with j ∉ P, f j) * ∏ j ∈ c with j ∈ P, f j :=
  prod_union (halves_disjoint P b c)

theorem marked_swap (P : Set I) (b c : Finset I) (f u : I → L)
    (e : ∀ i ∈ b, i ∉ P → u i = 0) :
    marked (swapIn P b c) f u =
      (∏ j ∈ b with j ∉ P, f j) * marked (c.filter (· ∈ P)) f u := by
  let s := b.filter (· ∉ P)
  let t := c.filter (· ∈ P)
  have q : Disjoint s t := halves_disjoint P b c
  rw [marked,swapIn,sum_union q,
    sum_eq_zero (s:=s) (fun i h => by
      obtain ⟨a,d⟩ := mem_filter.mp h
      rw [e i a d,zero_mul]),zero_add,marked,mul_sum]
  apply sum_congr rfl
  intro i h
  have w : i ∉ s := disjoint_right.mp q h
  have v : (s ∪ t).erase i = s ∪ t.erase i := by
    ext j
    by_cases r : j = i <;> simp [r,w]
  rw [v,prod_union (q.mono_right (erase_subset _ _)),mul_left_comm]

theorem marked_congr (e : ∀ i ∈ b, f i = g i ∧ u i = v i) : marked b f u = marked b g v := by
  apply sum_congr rfl
  intro i h
  rw [(e i h).2]
  exact congrArg (v i * ·) (prod_congr rfl (fun j q => (e j (mem_of_mem_erase q)).1))

theorem exchange_product
    (a : ∀ i ∈ b ∪ c, i ∈ P → f i = g i ∧ u i = v i)
    (z : ∀ i ∈ b ∪ c, i ∉ P → u i = 0 ∧ v i = 0) :
    marked b f u * (∏ j ∈ c, g j) =
      (∏ j ∈ swapIn P b c, f j) * marked (swapIn P c b) g v := by
  have e := marked_swap P b b f u (fun i h q => (z i (mem_union_left _ h) q).1)
  rw [swap_self] at e
  have t := product_swap P c c g
  rw [swap_self] at t
  have q : marked (b.filter (· ∈ P)) f u = marked (b.filter (· ∈ P)) g v := by
    apply marked_congr
    intro i r
    obtain ⟨y,x⟩ := mem_filter.mp r
    exact a i (mem_union_left _ y) x
  have r : (∏ j ∈ c with j ∈ P, f j) = ∏ j ∈ c with j ∈ P, g j := by
    apply prod_congr rfl
    intro i p
    obtain ⟨y,x⟩ := mem_filter.mp p
    exact (a i (mem_union_right _ y) x).1
  rw [e,t,product_swap,marked_swap P c b g v
    (fun i h y => (z i (mem_union_right _ h) y).2),q,r]
  ac_rfl

end

def ordinary (S A : I → Finset X) (D : Finset X) (f : I → L) (b : Finset I) :=
  if Covers S A D b then ∏ i ∈ b, f i else 0

def inserted (S A : I → Finset X) (D : Finset X) (f u : I → L) (b : Finset I) :=
  if Covers S A D b then marked b f u else 0


theorem exchange_marked {Z : Set X}
    (r : ∀ i, A i ⊆ S i) (s : Separates S (b ∪ c) P Z)
    (e : ∀ x ∈ Z, (x ∈ D ↔ x ∈ E))
    (a : ∀ i ∈ b ∪ c, i ∈ P → f i = g i ∧ u i = v i)
    (z : ∀ i ∈ b ∪ c, i ∉ P → u i = 0 ∧ v i = 0) :
    inserted S A D f u b * ordinary S A E g c =
      ordinary S A D f (swapIn P b c) * inserted S A E g v (swapIn P c b) := by
  unfold inserted ordinary
  by_cases h : Covers S A D b ∧ Covers S A E c
  · have j := (exchange_iff r s e).mp h
    rw [ite_eq_left h.1,ite_eq_left h.2,ite_eq_left j.1,ite_eq_left j.2]
    exact exchange_product a z
  · have j := mt (exchange_iff r s e).mpr h
    rcases not_and_or.mp h with h|h <;> rcases not_and_or.mp j with j|j <;> simp [h,j]


end
end Theory.WilsonPacking
