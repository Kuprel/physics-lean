import math.SingletClusters

/-!
# Counting closed colour lines directly

A contraction e pairs the two outgoing legs at each left vertex with
incoming legs on the right. Join the two legs on each side. One colour is
free on each resulting connected component. The quotient below is defined
by all compatible colourings, so its definition needs no choice of a walk
or an orientation of the components.
-/
namespace Theory.SingletLoops
noncomputable section
set_option autoImplicit false
open SingletClusters Function
open scoped Classical

variable {A B : Type} (e : Legs A ≃ Legs B)

def agrees {D : ℕ} (a : A → Fin D) (b : B → Fin D) : Prop := ∀ i, tag a i = tag b (e i)

def joined : Setoid A where
  r i j := ∀ (D : ℕ) (a : A → Fin D) (b : B → Fin D), agrees e a b → a i = a j
  iseqv := ⟨fun _ _ _ _ _ => rfl,fun h _ _ _ v => (h _ _ _ v).symm,
    fun h k _ _ _ v => (h _ _ _ v).trans (k _ _ _ v)⟩

abbrev Line := Quotient (joined e)

def left (i : A) : Line e := Quotient.mk (joined e) i

def right (j : B) : Line e := left e (e.symm (j,0)).1

theorem covers : Surjective (left e) := Quotient.mk_surjective

theorem path (i : Legs A) : left e i.1 = right e (e i).1 := by
  apply Quotient.sound
  intro D a b h
  have v := h (e.symm ((e i).1,0))
  rw [Equiv.apply_symm_apply] at v
  exact (h i).trans v.symm

theorem covers_right : Surjective (right e) := by
  intro q
  obtain ⟨i,rfl⟩ := covers e q
  exact ⟨(e (i,0)).1,(path e (i,0)).symm⟩

abbrev Paint (D : ℕ) := {z : (A → Fin D) × (B → Fin D) // agrees e z.1 z.2}

def paint (D : ℕ) : (Line e → Fin D) ≃ Paint e D where
  toFun u := ⟨(u ∘ left e,u ∘ right e),fun i => congrArg u (path e i)⟩
  invFun z := Quotient.lift z.val.1 (fun _ _ h => h D _ _ z.property)
  left_inv u := funext (fun q => Quotient.inductionOn q fun _ => rfl)
  right_inv z := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    have t := z.property (e.symm (j,0))
    rw [Equiv.apply_symm_apply] at t
    exact t

variable [Fintype A]

noncomputable instance : Fintype (Line e) := Fintype.ofSurjective _ (covers e)

def loops : ℕ := Fintype.card (Line e)

theorem le_left : loops e ≤ Fintype.card A := Fintype.card_le_of_surjective _ (covers e)

theorem pos [Nonempty A] : 0 < loops e :=
  Fintype.card_pos_iff.mpr (Nonempty.map (left e) inferInstance)

variable [Fintype B]

theorem le_right : loops e ≤ Fintype.card B := Fintype.card_le_of_surjective _ (covers_right e)

theorem count [DecidableEq A] [DecidableEq B] (D : ℕ) : Fintype.card (Paint e D) = D ^ loops e := by
  rw [← Fintype.card_congr (paint e D),Fintype.card_fun,Fintype.card_fin,loops]

end
end Theory.SingletLoops
