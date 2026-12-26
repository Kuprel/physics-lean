import math.WilsonMarginal

/-!
# One-site recursion for signed exact covers

At an unflagged site a packing may leave the site empty. Otherwise
the unique member covering the site contributes its own coefficient
times the signed sum with all sites of its support excluded.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

variable {f g u v : I → ℂ} {T H : Finset X} {i : I} {x : X}


def visit (S : I → Finset X) (f : I → ℂ) (x : X) (i : I) := if x ∈ S i then f i else 0

def free (D : Finset X) (x : X) : ℂ := if x ∈ D then 0 else 1

theorem marked_visit (r : Outside S A D T b) (h : i ∈ b) (l : x ∈ S i) (f : I → ℂ) :
    marked b f (visit S f x) = ∏ j ∈ b, f j := by
  rw [marked,sum_eq_single_of_mem i h]
  · rw [visit,ite_eq_left l,mul_prod_erase _ _ h]
  intro j q n
  rw [visit,ite_eq_right (disjoint_left.mp (r.1.1 h q n.symm) l),zero_mul]

theorem differentiate_site (d : ∀ i, A i ⊆ S i) (z : x ∉ T) (f : I → ℂ) (b : Finset I) :
    entry S A D T f b - free D x * entry S A D (insert x T) f b =
      derivative S A D T f (visit S f x) b := by
  by_cases h : x ∈ D
  · rw [free,ite_eq_left h,zero_mul,sub_zero,entry,derivative]
    split
    next u =>
      have k : x ∈ D \ T := mem_sdiff.mpr ⟨h,z⟩
      rw [← u.1.2] at k
      obtain ⟨i,g,a⟩ := mem_biUnion.mp k
      exact (marked_visit u g (d i a) f).symm
    next => rfl
  rw [free,ite_eq_right h,one_mul,entry,entry,derivative]
  simp only [outside_skip h]
  by_cases q : Outside S A D T b
  · rw [ite_eq_left q,ite_eq_left q]
    by_cases a : ∀ i ∈ b, x ∉ S i
    · rw [ite_eq_left ⟨q,a⟩,sub_self,marked]
      symm
      exact sum_eq_zero fun i t => by rw [visit,ite_eq_right (a i t),zero_mul]
    rw [ite_eq_right (fun r => a r.2),sub_zero]
    push Not at a
    obtain ⟨i,g,k⟩ := a
    exact (marked_visit q g k f).symm
  simp [q]

omit [DecidableEq I] in
def row (S A : I → Finset X) (D T : Finset X) (f : I → ℂ) (x : X) (i : I) :=
  live S A D T (visit S f x) i * sector S A D f (T ∪ S i)

omit [DecidableEq I] in
theorem row_summable (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (r : Summable (fun i => ‖visit S f x i‖)) (D T : Finset X) :
    Summable (row S A D T f x) :=
  marginal_series d p q r D T

theorem sector_recursion (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (r : Summable (fun i => ‖visit S f x i‖))
    (D : Finset X) (z : x ∉ T) :
    sector S A D f T =
      free D x * sector S A D f (insert x T) + ∑' i, row S A D T f x i := by
  rw [← sub_eq_iff_eq_add',sector,sector,← tsum_mul_left,← Summable.tsum_sub
    (sector_series d p q D T).1.of_norm
    ((sector_series d p q D (insert x T)).1.of_norm.mul_left _)]
  simp_rw [differentiate_site d z]
  exact marginal d p q r D T


def minor (P Q : Finset X → ℂ) (H T : Finset X) :=
  P H * Q T - Q H * P T

def splitRow (S A : I → Finset X) (D E T : Finset X) (f g : I → ℂ)
    (x : X) (H : Finset X) (i : I) :=
  sector S A D f H * row S A E T g x i - sector S A E g H * row S A D T f x i

omit [DecidableEq I] in
theorem split_close (m : ∀ y ∈ S i, y ∈ D ↔ y ∈ E) (e : f i = g i) :
    splitRow S A D E T f g x H i = live S A D T (visit S f x) i *
      minor (sector S A D f) (sector S A E g) H (T ∪ S i) := by
  have u : S i ∩ D = S i ∩ E := by
    ext y
    by_cases q : y ∈ S i
    · simp [q,m y q]
    simp [q]
  have l : live S A E T (visit S g x) i = live S A D T (visit S f x) i := by
    have b : Fits S A E T i ↔ Fits S A D T i := by simp [Fits,u]
    by_cases a : Fits S A E T i
    · rw [live,live,ite_eq_left a,ite_eq_left (b.mp a),visit,visit,e]
    rw [live,live,ite_eq_right a,ite_eq_right (mt b.mpr a)]
  rw [splitRow,row,row,l,minor]
  ring

theorem minor_recursion (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (fun i => ‖f i‖)) (s : Paid A (fun i => ‖g i‖))
    (r : Summable (fun i => ‖visit S f x i‖)) (t : Summable (fun i => ‖visit S g x i‖))
    (e : x ∈ D ↔ x ∈ E) (H : Finset X) (z : x ∉ T) :
    Summable (splitRow S A D E T f g x H) ∧
    minor (sector S A D f) (sector S A E g) H T =
      free D x * minor (sector S A D f) (sector S A E g) H (insert x T) +
      ∑' i, splitRow S A D E T f g x H i := by
  have y := (row_summable d p s t E T).mul_left (sector S A D f H)
  have u := (row_summable d p q r D T).mul_left (sector S A E g H)
  refine ⟨y.sub u,?_⟩
  have v : free D x = free E x := by simp [free,e]
  unfold splitRow
  rw [y.tsum_sub u,tsum_mul_left,tsum_mul_left,minor,minor,
    sector_recursion d p q r D z,sector_recursion d p s t E z,v]
  ring


end
end Theory.WilsonPacking
