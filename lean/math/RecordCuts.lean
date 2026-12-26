import Mathlib
import math.Irreducible

/-!
# Joint readout at one observer in a finite event graph

A slot carries one bit. A link of integer capacity k has k parallel slots.
Each initial bit has its own index, so the possible records are all functions
B → Bool. Allow arbitrary deterministic local processing, including coding
across bits. A topological order allows coincident event times.

The cut inequalities imply a matching. Each packet at a vertex needs one
outgoing slot. An incoming slot can instead match itself, leaving that slot
unused. This reduces single-observer routing to Hall's theorem.
-/

namespace Theory.Records
noncomputable section
open Finset
open scoped Classical
variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B]

structure Network (V E B : Type*) where
  src : E → V
  dst : E → V
  origin : B → V
  observer : V
  rank : V → ℕ
  later : ∀ e, rank (src e) < rank (dst e)

namespace Network

variable (G : Network V E B)

def initial (S : Finset V) := univ.filter (fun b => G.origin b ∈ S)
def leaving (S : Finset V) := univ.filter (fun e => G.src e ∈ S ∧ G.dst e ∉ S)

def Cuts := ∀ S : Finset V, G.observer ∉ S → (G.initial S).card ≤ (G.leaving S).card

/-- What two records look like at a vertex under the proposed protocol. -/
def Agree (f : (B → Bool) → E → Bool) (x y : B → Bool) (v : V) :=
  (∀ b, G.origin b = v → x b = y b) ∧ (∀ e, G.dst e = v → f x e = f y e)

/-- Locality means each slot value is fixed by the local record and
arriving messages. Readout means the observer's data determine the record. -/
def Readable := ∃ f : (B → Bool) → E → Bool,
  (∀ x y e, G.Agree f x y (G.src e) → f x e = f y e) ∧
  (∀ x y, G.Agree f x y G.observer → x = y)

omit [Fintype V] [Fintype E] [Fintype B] in
theorem outside {f : (B → Bool) → E → Bool}
    (locality : ∀ x y e, G.Agree f x y (G.src e) → f x e = f y e)
    {S : Finset V} {x y : B → Bool}
    (hx : ∀ b, G.origin b ∉ S → x b = y b)
    (he : ∀ e, G.src e ∈ S → G.dst e ∉ S → f x e = f y e)
    (v : V) (hv : v ∉ S) : G.Agree f x y v := by
  induction v using WellFounded.induction (measure G.rank).wf with
  | h v ih =>
    refine ⟨fun b hb => hx b (hb.symm ▸ hv),fun e hdst => ?_⟩
    subst v
    by_cases h : G.src e ∈ S
    · exact he _ h hv
    · exact locality x y _ (ih _ (G.later e) h)

omit [Fintype V] in
theorem necessary (h : G.Readable) : G.Cuts := by
  obtain ⟨f,hl,hr⟩ := h
  intro S hS
  let input (x : G.initial S → Bool) (b : B) :=
    if hb : b ∈ G.initial S then x ⟨b,hb⟩ else false
  let cross (x : G.initial S → Bool) (e : G.leaving S) := f (input x) e.val
  have hi : Function.Injective cross := by
    intro x y he
    have heq : input x = input y := by
      apply hr
      refine G.outside hl ?_ ?_ _ hS
      · intro b hb
        simp [input,initial,hb]
      · intro e h₁ h₂
        exact congrFun he ⟨e,mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩⟩
    funext b
    simpa [input,b.property] using congrFun heq b.val
  have ht := Fintype.card_le_of_injective cross hi
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

def place : B ⊕ E → V := Sum.elim G.origin G.dst

abbrev Demand := {d : B ⊕ E // G.place d ≠ G.observer}

def options (d : G.Demand) :=
  univ.filter (fun e => G.src e = G.place d.val ∨ d.val = Sum.inr e)

omit [Fintype V] in
theorem match_slots (h : G.Cuts) :
    ∃ p : G.Demand → E, Function.Injective p ∧ ∀ d, p d ∈ G.options d := by
  apply (all_card_le_biUnion_card_iff_existsInjective' G.options).mp
  intro s
  let T := s.image (fun d => d.val)
  let S := T.image G.place
  let I := univ.filter (fun e => Sum.inr e ∈ T)
  have hs : G.observer ∉ S := by
    intro ho
    obtain ⟨d,hd,he⟩ := mem_image.mp ho
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact a.property he
  have ht : T ⊆ (G.initial S).disjSum I := by
    rintro (b|e) hd
    · exact mem_disjSum.mpr (Or.inl ⟨b,mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨Sum.inl b,hd,rfl⟩⟩,rfl⟩)
    · exact mem_disjSum.mpr (Or.inr ⟨e,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩)
  have hi : Disjoint (G.leaving S) I := by
    refine disjoint_left.mpr fun e he hi => ?_
    exact (mem_filter.mp he).2.2 (mem_image.mpr ⟨Sum.inr e,(mem_filter.mp hi).2,rfl⟩)
  have hu : G.leaving S ∪ I ⊆ s.biUnion G.options := by
    intro e he
    rcases mem_union.mp he with h₁|h₂
    · obtain ⟨d,hd,hp⟩ := mem_image.mp (mem_filter.mp h₁).2.1
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,Or.inl hp.symm⟩⟩
    · obtain ⟨a,ha,hp⟩ := mem_image.mp (mem_filter.mp h₂).2
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,Or.inr hp⟩⟩
  calc
    s.card = T.card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := card_le_card ht
    _ = (G.initial S).card + I.card := card_disjSum _ _
    _ ≤ (G.leaving S).card + I.card := Nat.add_le_add_right (h S hs) _
    _ = _ := (card_union_of_disjoint hi).symm
    _ ≤ _ := card_le_card hu

end Network


namespace Network

variable (G : Network V E B) (p : G.Demand → E)

/-- Route a matched bit forward. A slot matched to itself or left
unmatched has constant value. Recursion follows the topological order. -/
def value (x : B → Bool) (z : B ⊕ E) : Bool :=
  match z with
  | .inl b => x b
  | .inr e =>
    if h : ∃ d, p d = e ∧ G.src e = G.place d.val then
      value x h.choose.val
    else false
termination_by G.rank (G.place z)
decreasing_by
  rw [← h.choose_spec.2]
  exact G.later e

def send (x : B → Bool) (e : E) := G.value p x (.inr e)

omit [Fintype V] in
theorem at_vertex {x y : B → Bool} {v : V} (h : G.Agree (G.send p) x y v)
    (z : B ⊕ E) (hz : G.place z = v) : G.value p x z = G.value p y z := by
  cases z with
  | inl b => rw [value,value,h.1 b hz]
  | inr e => exact h.2 e hz

omit [Fintype V] in
theorem local_send (x y : B → Bool) (e : E) (h : G.Agree (G.send p) x y (G.src e)) :
    G.send p x e = G.send p y e := by
  unfold send
  rw [value,value]
  split
  · rename_i h'
    exact G.at_vertex p h _ h'.choose_spec.2.symm
  · rfl

theorem decode (hi : Function.Injective p)
    (hp : ∀ d, G.src (p d) = G.place d.val ∨ d.val = Sum.inr (p d))
    (x y : B → Bool) (h : G.Agree (G.send p) x y G.observer)
    (z : B ⊕ E) : G.value p x z = G.value p y z := by
  let m := univ.sup G.rank
  induction z using WellFounded.induction (measure (fun z => m - G.rank (G.place z))).wf with
  | h z ih =>
    by_cases ho : G.place z = G.observer
    · exact G.at_vertex p h z ho
    let d : G.Demand := ⟨z,ho⟩
    rcases hp d with hd|hd
    · have he : ∃ a, p a = p d ∧ G.src (p d) = G.place a.val := ⟨d,rfl,hd⟩
      have hl : G.rank (G.place z) < G.rank (G.dst (p d)) := hd ▸ G.later (p d)
      have hu : G.rank (G.dst (p d)) ≤ m := le_sup (mem_univ _)
      have hh := ih (Sum.inr (p d)) (Nat.sub_lt_sub_left (hl.trans_le hu) hl)
      rw [value,value,dite_eq_left he,dite_eq_left he,hi he.choose_spec.1] at hh
      exact hh
    · have he : ¬ ∃ a, p a = p d ∧ G.src (p d) = G.place a.val := by
        rintro ⟨a,ha,hg⟩
        rw [hi ha,hd] at hg
        have hl := G.later (p d)
        rw [hg] at hl
        exact (lt_irrefl _) hl
      change G.value p x d.val = G.value p y d.val
      rw [hd,value,value,dite_eq_right he,dite_eq_right he]

theorem sufficient (h : G.Cuts) : G.Readable := by
  obtain ⟨q,hi,hq⟩ := G.match_slots h
  refine ⟨G.send q,G.local_send q,fun x y ha => ?_⟩
  funext b
  have he := G.decode q hi (fun d => (mem_filter.mp (hq d)).2) x y ha (.inl b)
  rwa [value,value] at he

theorem jointly_accessible_records : G.Readable ↔ G.Cuts :=
  ⟨G.necessary,G.sufficient⟩

end Network


end
end Theory.Records
