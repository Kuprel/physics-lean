import math.WilsonPacking

/-!
# Exchange across a separating cut between two exact covers

The cut can be chosen using the union of the two families. Switching
their interiors preserves that union, so performing the same switch
again recovers both families.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}


def swapIn (P : Set I) (b c : Finset I) :=
  b.filter (· ∉ P) ∪ c.filter (· ∈ P)

variable {P : Set I}

omit [DecidableEq X] in
theorem mem_swapIn {i : I} : i ∈ swapIn P b c ↔ (if i ∈ P then i ∈ c else i ∈ b) := by
  by_cases h : i ∈ P <;> simp [swapIn,h]

omit [DecidableEq X] in
theorem swap_union (P : Set I) (b c : Finset I) :
    swapIn P b c ∪ swapIn P c b = b ∪ c := by
  ext i
  simp only [mem_union,mem_swapIn]
  by_cases h : i ∈ P <;> simp [h,or_comm]

omit [DecidableEq X] in
theorem swap_twice (P : Set I) (b c : Finset I) :
    swapIn P (swapIn P b c) (swapIn P c b) = b := by
  ext i
  simp only [mem_swapIn]
  by_cases h : i ∈ P <;> simp [h]

omit [DecidableEq X] in
theorem swap_self (P : Set I) (b : Finset I) : swapIn P b b = b := by
  ext i
  simp [mem_swapIn]

omit [DecidableEq X] in
def exchange (p : Finset I → Set I) : Equiv.Perm (Finset I × Finset I) :=
  let f := fun v : Finset I × Finset I =>
    let P := p (v.1 ∪ v.2)
    (swapIn P v.1 v.2,swapIn P v.2 v.1)
  have a : Function.Involutive f := by
    rintro ⟨b,c⟩
    dsimp only [f]
    rw [swap_union,swap_twice,swap_twice]
  ⟨f,f,a,a⟩

def Covers (S A : I → Finset X) (D : Finset X) (b : Finset I) :=
  (b : Set I).Pairwise (fun i j => Disjoint (S i) (S j)) ∧ b.biUnion A = D

def Separates (S : I → Finset X) (B : Finset I) (P : Set I) (Z : Set X) :=
  ∀ i ∈ B, ∀ x ∈ S i, (i ∈ P ↔ x ∈ Z)


variable {Z : Set X}

omit [DecidableEq X] in
theorem Separates.reverse (s : Separates S (b ∪ c) P Z) :
    Separates S (c ∪ b) P Z := by rwa [union_comm]

omit [DecidableEq X] in
theorem Separates.origin (s : Separates S (b ∪ c) P Z)
    {i : I} (h : i ∈ swapIn P b c) {x : X} (a : x ∈ S i) :
    (x ∈ Z → i ∈ c) ∧ (x ∉ Z → i ∈ b) := by
  have m : i ∈ b ∪ c := (swap_union P b c) ▸ mem_union_left _ h
  rw [mem_swapIn,if_congr (s _ m _ a) rfl rfl] at h
  by_cases q : x ∈ Z
  · rw [ite_eq_left q] at h
    exact ⟨fun _ => h,fun r => False.elim (r q)⟩
  rw [ite_eq_right q] at h
  exact ⟨fun r => False.elim (q r),fun _ => h⟩

theorem Covers.exchange (u : Covers S A D b) (v : Covers S A E c)
    (a : ∀ i, A i ⊆ S i) (s : Separates S (b ∪ c) P Z)
    (e : ∀ x ∈ Z, (x ∈ D ↔ x ∈ E)) :
    Covers S A D (swapIn P b c) := by
  constructor
  · intro i hi j hj n
    apply disjoint_left.mpr
    intro x r t
    have f := s.origin hi r
    have g := s.origin hj t
    by_cases h : x ∈ Z
    · exact disjoint_left.mp (v.1 (f.1 h) (g.1 h) n) r t
    exact disjoint_left.mp (u.1 (f.2 h) (g.2 h) n) r t
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,h,m⟩
    have f := s.origin h (a i m)
    by_cases g : x ∈ Z
    · rw [e x g,← v.2]
      exact mem_biUnion.mpr ⟨i,f.1 g,m⟩
    rw [← u.2]
    exact mem_biUnion.mpr ⟨i,f.2 g,m⟩
  intro h
  by_cases g : x ∈ Z
  · rw [e x g,← v.2] at h
    obtain ⟨i,r,t⟩ := mem_biUnion.mp h
    exact ⟨i,mem_swapIn.mpr (by rw [ite_eq_left ((s i (mem_union_right _ r) x (a i t)).mpr g)]; exact r),t⟩
  rw [← u.2] at h
  obtain ⟨i,r,t⟩ := mem_biUnion.mp h
  have z := mt (s i (mem_union_left _ r) x (a i t)).mp g
  exact ⟨i,mem_swapIn.mpr (by rwa [ite_eq_right z]),t⟩


theorem exchange_iff (a : ∀ i, A i ⊆ S i) (s : Separates S (b ∪ c) P Z)
    (e : ∀ x ∈ Z, (x ∈ D ↔ x ∈ E)) :
    Covers S A D b ∧ Covers S A E c ↔
      Covers S A D (swapIn P b c) ∧ Covers S A E (swapIn P c b) := by
  have e' : ∀ x ∈ Z, x ∈ E ↔ x ∈ D := fun x h => (e x h).symm
  refine ⟨fun h => ⟨h.1.exchange h.2 a s e,h.2.exchange h.1 a s.reverse e'⟩,?_⟩
  rintro ⟨u,v⟩
  have t : Separates S (swapIn P b c ∪ swapIn P c b) P Z := by rwa [swap_union]
  simpa only [swap_twice] using And.intro (u.exchange v a t e) (v.exchange u a t.reverse e')

omit [DecidableEq X] in
theorem swap_cost (f : I → ℕ) (P : Set I) (b c : Finset I) :
    (∑ i ∈ swapIn P b c, f i) + (∑ i ∈ swapIn P c b, f i) =
      (∑ i ∈ b, f i) + ∑ i ∈ c, f i := by
  have v : swapIn P b c ∩ swapIn P c b = b ∩ c := by
    ext i
    simp only [mem_inter,mem_swapIn]
    by_cases h : i ∈ P <;> simp [h,and_comm]
  rw [← sum_union_inter,swap_union,v,sum_union_inter]


end
end Theory.WilsonPacking
