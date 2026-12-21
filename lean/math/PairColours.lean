import math.PairRemoval

/-!
# Colour constraints after removing a pair

When both legs land at one vertex, one colour becomes free. When
the legs land at different vertices, the surviving edge fixes it.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open Equiv SingletMinor SingletLoops SingletClusters
open scoped Classical

variable {k D : ℕ} (a : More k) (b : Option (Slots k)) (u : Wick k)

abbrev Colours (k D : ℕ) := Fin k → Fin D

def drop (t : Colours (k+1) D) : Colours k D := fun i => t (swap 0 a.1 i.succ)

def put (c : Fin D) (t : Colours k D) : Colours (k+1) D :=
  (Fin.cons c t : Colours (k+1) D) ∘ swap 0 a.1

@[simp] theorem put_main (c : Fin D) (t : Colours k D) : put a c t a.1 = c := by simp [put]

@[simp] theorem put_drop (c : Fin D) (t : Colours k D) : drop a (put a c t) = t := by
  ext i
  simp [put,drop]

theorem recover (t : Colours (k+1) D) : put a (t a.1) (drop a t) = t := by
  let q := t ∘ swap 0 a.1
  have e : t a.1 = q 0 := by simp [q]
  rw [e]
  change (Fin.cons (q 0) (Fin.tail q) : Colours (k+1) D) ∘ swap 0 a.1 = t
  rw [Fin.cons_self_tail]
  ext i
  simp [q]

def forced (s : Colours k D) (c : Fin D) : Prop := ∀ j, b = some j → c = tag s j

theorem mate (t : Colours (k+1) D) :
    tag t (move a (0,1)) = t a.1 := by simp [tag,move]

theorem later (t : Colours (k+1) D) (i : Slots k) :
    tag t (move a (up i)) = tag (drop a t) i := rfl

theorem rule (t : Colours (k+1) D) :
    t a.1 = tag t (peel k (a,b,u) (0,1)) ↔ forced b (drop a t) (t a.1) := by
  rw [second]
  cases b with
  | none =>
    change t a.1 = tag t (move a (0,1)) ↔ _
    simp [mate,forced]
  | some j =>
    change t a.1 = tag t (move a (up j)) ↔ _
    simp [later,forced]

theorem through (t : Colours (k+1) D) (h : forced b (drop a t) (t a.1)) (i : Slots k) :
    tag t (peel k (a,b,u) (up i)) = tag (drop a t) (u i) := by
  cases b with
  | none => rw [closed,later]
  | some j =>
    rw [open_edge]
    split
    · rename_i v
      rw [mate,v]
      exact h j rfl
    rw [later]

theorem compatible (s t : Colours (k+1) D) :
    agrees (peel k (a,b,u)) s t ↔
      s 0 = t a.1 ∧ forced b (drop a t) (t a.1) ∧ agrees u (Fin.tail s) (drop a t) := by
  constructor
  · intro q
    have z : s 0 = t a.1 := by simpa only [head,tag] using q (0,0)
    have j := (rule a b u t).mp (z.symm.trans (q (0,1)))
    refine ⟨z,j,fun i => ?_⟩
    exact (q (up i)).trans (through a b u t j i)
  rintro ⟨z,j,p⟩ l
  obtain ⟨(_|_|i),rfl⟩ := (draw k).surjective l
  · change s 0 = tag t (peel k (a,b,u) (0,0))
    rw [head]
    exact z
  · exact z.trans ((rule a b u t).mpr j)
  exact (p i).trans (through a b u t j i).symm

end
end Theory.PairRemoval
