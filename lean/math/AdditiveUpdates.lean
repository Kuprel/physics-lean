import Mathlib.Algebra.BigOperators.Fin

/-!
# Additive changes under sequences of operations

An operation preserves a domain and increases a chosen observable by a
constant. The operations need not commute, even when the increments do.
-/

namespace Theory.AdditiveUpdates

/-- Compose two verified transitions without evaluating either one again. -/
theorem apply_then {X Y Z : Type*} {x : X} {y : Y} {z : Z}
    {f : X → Y} {g : Y → Z} (hf : f x = y) (hg : g y = z) : (g ∘ f) x = z :=
  (congrArg g hf).trans hg

variable {X M : Type*}

def Adds [Add M] (valid : X → Prop) (read : X → M) (f : X → X) (a : M) : Prop :=
  ∀ x, valid x → valid (f x) ∧ read (f x) = read x + a

def batch {n : ℕ} (f : Fin n → X → X) (x : X) : X :=
  (List.finRange n).foldl (fun y i => f i y) x

variable {valid : X → Prop} {read : X → M} {f g : X → X} {a b : M}

theorem Adds.comp [AddSemigroup M] (hf : Adds valid read f a) (hg : Adds valid read g b) :
    Adds valid read (g ∘ f) (a + b) := by
  intro x hx
  obtain ⟨hy,hu⟩ := hf x hx
  obtain ⟨hz,hv⟩ := hg _ hy
  exact ⟨hz,by rw [Function.comp_apply,hv,hu,add_assoc]⟩

theorem Adds.fixed [AddCancelMonoid M] (hf : Adds valid read f a)
    {x : X} (hx : valid x) (fix : f x = x) : a = 0 := by
  have eq := (hf x hx).2
  rw [fix] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem fold_adds [AddMonoid M] {ι : Type*} {F : ι → X → X} {A : ι → M}
    (h : ∀ i, Adds valid read (F i) (A i)) (l : List ι) :
    Adds valid read (fun x => l.foldl (fun y i => F i y) x) (l.map A).sum := by
  induction l with
  | nil => intro x hx; simp [hx]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h i).comp ih

theorem batch_adds [AddCommMonoid M] {n : ℕ} {F : Fin n → X → X} {A : Fin n → M}
    (h : ∀ i, Adds valid read (F i) (A i)) :
    Adds valid read (batch F) (∑ i, A i) := by
  rw [Fin.sum_univ_def]
  exact fold_adds h _

end Theory.AdditiveUpdates
