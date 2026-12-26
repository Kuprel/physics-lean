import Mathlib
import math.Irreducible

/-!
# A finite family of intervals covering the line admits a subcover of multiplicity at most two
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def Covers (A : ι → Finset ι) (S : Finset ι) := ∀ j, ∃ i ∈ S, j ∈ A i

def exclusive (A : ι → Finset ι) (S : Finset ι) (i j : ι) :=
  j ∈ A i ∧ ∀ k ∈ S, j ∈ A k → k = i

def Intervals (A : ι → Finset ι) :=
  ∀ i, ∀ {j k l}, j ≤ k → k ≤ l → j ∈ A i → l ∈ A i → k ∈ A i

variable {A : ι → Finset ι} {S : Finset ι}

theorem prune (h : ∀ i, i ∈ A i) :
    ∃ S, Covers A S ∧ ∀ i ∈ S, ∃ j, exclusive A S i j := by
  let T := univ.filter (Covers A)
  have b : T.Nonempty := ⟨univ,mem_filter.mpr
    ⟨mem_univ _,fun i => ⟨i,mem_univ _,h i⟩⟩⟩
  obtain ⟨S,t,f⟩ := exists_min_image T card b
  have c := (mem_filter.mp t).2
  refine ⟨S,c,fun i hi => ?_⟩
  have n : ¬ Covers A (S.erase i) :=
    fun u => (card_erase_lt_of_mem hi).not_ge (f _ (mem_filter.mpr ⟨mem_univ _,u⟩))
  unfold Covers at n
  push Not at n
  obtain ⟨j,m⟩ := n
  have k (l : ι) (p : l ∈ S) (q : j ∈ A l) : l = i :=
    eq_of_mem_of_notMem_erase p fun e => m l e q
  obtain ⟨l,p,q⟩ := c j
  exact ⟨j,(k l p q) ▸ q,k⟩

omit [Fintype ι] in
theorem no_middle (h : Intervals A) {a b c x y z j : ι}
    (u : a ∈ S) (w : c ∈ S) (d : a ≠ b) (e : c ≠ b)
    (p : exclusive A S a x) (q : exclusive A S b y) (r : exclusive A S c z)
    (s : j ∈ A a) (t : j ∈ A c) (g : x ≤ y) (k : y ≤ z) : False := by
  rcases le_total j y with l|l
  · exact e (q.2 c w (h c l k t r.1))
  exact d (q.2 a u (h a g l p.1 s))

omit [Fintype ι] in
theorem overlap_le_two (h : Intervals A) (p : ∀ i ∈ S, ∃ j, exclusive A S i j) (j : ι) :
    (S.filter fun i => j ∈ A i).card ≤ 2 := by
  by_contra! n
  obtain ⟨a,u,b,v,c,w,d,e,f⟩ := two_lt_card.mp n
  obtain ⟨ha,ma⟩ := mem_filter.mp u
  obtain ⟨hb,mb⟩ := mem_filter.mp v
  obtain ⟨hc,mc⟩ := mem_filter.mp w
  obtain ⟨x,X⟩ := p a ha
  obtain ⟨y,Y⟩ := p b hb
  obtain ⟨z,Z⟩ := p c hc
  rcases le_total x y with i|i
  · rcases le_total y z with l|l
    · exact no_middle h ha hc d f.symm X Y Z ma mc i l
    rcases le_total x z with o|o
    · exact no_middle h ha hb e f X Z Y ma mb o l
    exact no_middle h hc hb e.symm d.symm Z X Y mc mb o i
  rcases le_total x z with l|l
  · exact no_middle h hb hc d.symm e.symm Y X Z mb mc i l
  rcases le_total y z with o|o
  · exact no_middle h hb ha f e Y Z X mb ma o l
  exact no_middle h hc ha f.symm d Z Y X mc ma o i

theorem cover (h : Intervals A) (u : ∀ i, i ∈ A i) :
    ∃ S : Finset ι, ∀ j, 1 ≤ (S.filter fun i => j ∈ A i).card ∧
      (S.filter fun i => j ∈ A i).card ≤ 2 := by
  obtain ⟨S,c,p⟩ := prune u
  refine ⟨S,fun j => ⟨?_,overlap_le_two h p j⟩⟩
  obtain ⟨i,d,f⟩ := c j
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨d,f⟩⟩

end
end Theory.MomentApproximation
