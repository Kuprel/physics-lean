import math.SingletDiagrams

/-!
# Removing two outgoing legs of a contraction

Select the target of the first leg using a move that sends whole
vertices to whole vertices. Then there are two cases for the second
leg. It can close the target vertex, or it can cut another edge.
This parametrization is bijective even for a single pair.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open Equiv SingletMinor SingletLoops
open scoped Classical

section
variable {A X : Type} (E : Option A ≃ X) (m : X → Perm X)

def route (z : X × Perm A) : Perm X := (E.permCongr z.2.optionCongr).trans (m z.1)

theorem first (h : ∀ x, m x (E none) = x) (x : X) (u : Perm A) :
    route E m (x,u) (E none) = x := by
  simp [route,h]

theorem injection (h : ∀ x, m x (E none) = x) : Function.Injective (route E m) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ e
  have z := DFunLike.congr_fun e (E none)
  rw [first E m h,first E m h] at z
  subst y
  refine Prod.ext rfl (optionCongr_injective (E.permCongr.injective ?_))
  ext a
  exact (m x).injective (DFunLike.congr_fun e a)

def split [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
    (h : ∀ x, m x (E none) = x) : X × Perm A ≃ Perm X :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card (route E m)).mpr
    ⟨injection E m h,Fintype.card_congr (((E.symm.prodCongr (Equiv.refl _)).trans
      Perm.decomposeOption.symm).trans E.permCongr)⟩)

end

variable {k : ℕ}

abbrev More (k : ℕ) := Slots (k+1)

def up (a : Slots k) : More k := (a.1.succ,a.2)

def draw (k : ℕ) : Option (Option (Slots k)) ≃ More k where
  toFun
    | none => (0,0)
    | some none => (0,1)
    | some (some i) => up i
  invFun p := Fin.cases (if p.2 = 0 then none else some none) (fun i => some (some (i,p.2))) p.1
  left_inv := by
    rintro (_|_|a)
    · simp
    · simp
    · simp [up]
  right_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero => fin_cases j <;> simp
    | succ a => simp [up]

def move (a : More k) : Perm (More k) :=
  (swap 0 a.1).prodCongr (swap 0 a.2)

theorem head_move (a : More k) : move a (draw k none) = a := by
  change (swap 0 a.1 0,swap 0 a.2 0) = a
  simp

def peel (k : ℕ) : More k × Option (Slots k) × Wick k ≃ Wick (k+1) :=
  ((Equiv.refl _).prodCongr Perm.decomposeOption.symm).trans (split (draw k) move head_move)

theorem head (a : More k) (b : Option (Slots k)) (u : Wick k) :
    peel k (a,b,u) (0,0) = a :=
  first (draw k) move head_move a _

theorem rest (a : More k) (b c : Option (Slots k)) (u : Wick k) :
    peel k (a,b,u) (draw k (some c)) =
      move a (draw k (some (swap none b (c.map u)))) := by
  change route (draw k) move (a,Perm.decomposeOption.symm (b,u)) _ = _
  simp only [route,trans_apply,permCongr_apply,symm_apply_apply,optionCongr_apply,Option.map_some]
  rfl

theorem second (a : More k) (b : Option (Slots k)) (u : Wick k) :
    peel k (a,b,u) (0,1) = move a (draw k (some b)) := by
  simpa [draw] using rest a b none u

theorem closed (a : More k) (u : Wick k) (i : Slots k) :
    peel k (a,none,u) (up i) = move a (up (u i)) := by
  simpa [draw] using rest a none (some i) u

theorem open_edge (a : More k) (b : Slots k) (u : Wick k) (i : Slots k) :
    peel k (a,some b,u) (up i) = move a (if u i = b then (0,1) else up (u i)) := by
  by_cases h : u i = b
  · simpa [draw,h] using rest a (some b) (some i) u
  simpa [draw,h,swap_apply_of_ne_of_ne] using rest a (some b) (some i) u

theorem product (f : More k → ℂ) :
    (∏ j, f j) = f (0,0) * (f (0,1) * ∏ i, f (up i)) := by
  rw [← Equiv.prod_comp (draw k) f,Fintype.prod_option,Fintype.prod_option]
  rfl

end
end Theory.PairRemoval
