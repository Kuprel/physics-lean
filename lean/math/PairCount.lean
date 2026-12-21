import math.PairColours

/-!
# The exact number of free colours at a pair removal
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open Equiv SingletMinor SingletLoops SingletClusters
open scoped Classical

variable {k D : ℕ} (a : More k) (b : Option (Slots k)) (u : Wick k)

abbrev Reserve (b : Option (Slots k)) (u : Wick k) (D : ℕ) :=
  {p : Fin D × Paint u D // forced b p.2.val.2 p.1}

def extract (p : Paint (peel k (a,b,u)) D) : Reserve b u D :=
  let h := (compatible a b u p.val.1 p.val.2).mp p.property
  ⟨(p.val.2 a.1,⟨(Fin.tail p.val.1,drop a p.val.2),h.2.2⟩),h.2.1⟩

def extend (p : Reserve b u D) : Paint (peel k (a,b,u)) D := by
  obtain ⟨⟨c,⟨⟨s,t⟩,h⟩⟩,f⟩ := p
  refine ⟨(Fin.cons c s,put a c t),(compatible a b u _ _).mpr ?_⟩
  simp only [Fin.cons_zero,put_main,put_drop,Fin.tail_cons]
  exact ⟨trivial,f,h⟩

def reserve (D : ℕ) : Paint (peel k (a,b,u)) D ≃ Reserve b u D where
  toFun := extract a b u
  invFun := extend a b u
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ (recover a p.val.2)
    change (Fin.cons (p.val.2 a.1) (Fin.tail p.val.1) : Colours (k+1) D) = p.val.1
    rw [← ((compatible a b u p.val.1 p.val.2).mp p.property).1,Fin.cons_self_tail]
  right_inv := by
    rintro ⟨⟨c,⟨⟨s,t⟩,h⟩⟩,f⟩
    refine Subtype.ext (Prod.ext (put_main a c t) (Subtype.ext (Prod.ext ?_ (put_drop a c t))))
    change Fin.tail (Fin.cons c s : Colours (k+1) D) = s
    rw [Fin.tail_cons]

def release (D : ℕ) : Reserve none u D ≃ Fin D × Paint u D where
  toFun := Subtype.val
  invFun x := ⟨x,fun _ e => nomatch e⟩
  left_inv _ := rfl
  right_inv _ := rfl

def bind (j : Slots k) (D : ℕ) : Reserve (some j) u D ≃ Paint u D where
  toFun p := p.val.2
  invFun p := ⟨(tag p.val.2 j,p),fun _ h => congrArg (tag p.val.2) (Option.some.inj h)⟩
  left_inv p := Subtype.ext (Prod.ext (p.property j rfl).symm rfl)
  right_inv _ := rfl

theorem close_count (D : ℕ) :
    D ^ loops (peel k (a,none,u)) = D * D ^ loops u := by
  rw [← count,Fintype.card_congr ((reserve a none u D).trans (release u D)),
    Fintype.card_prod,Fintype.card_fin,count]

theorem tie_count (j : Slots k) (D : ℕ) :
    D ^ loops (peel k (a,some j,u)) = D ^ loops u := by
  rw [← count,Fintype.card_congr ((reserve a (some j) u D).trans (bind u j D)),count]

theorem close_lines : loops (peel k (a,none,u)) = loops u + 1 := by
  apply (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
  dsimp only
  rw [close_count,pow_succ,mul_comm]

theorem tie_lines (j : Slots k) : loops (peel k (a,some j,u)) = loops u := by
  exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective (tie_count a u j 2)

theorem close_deficit : deficit (peel k (a,none,u)) = deficit u := by
  rw [deficit,deficit,close_lines]
  omega

theorem tie_deficit (j : Slots k) : deficit (peel k (a,some j,u)) = deficit u + 1 := by
  rw [deficit,deficit,tie_lines]
  have := upper u
  omega

end
end Theory.PairRemoval
