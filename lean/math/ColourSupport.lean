import Mathlib
import math.Irreducible

/-!
# Occupied colours in a pair of assignments

Suppose a contraction vanishes on unequal supports, and depends only on
which labels agree. Its sum at rank D is the binomial transform of its
sums over onto labellings. This identity also includes empty assignments.
-/
namespace Theory.ColourSupport
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical

variable {A B : Type} {r D : ℕ}

abbrev Onto (A : Type) (r : ℕ) := {a : A → Fin r // Surjective a}

def embed (s : Finset (Fin D)) (i : Fin s.card) : Fin D := s.equivFin.symm i

theorem embed_inj (s : Finset (Fin D)) : Injective (embed s) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

variable [Fintype A] [Fintype B]

def used (a : A → Fin D) : Finset (Fin D) := univ.image a

theorem mem {a : A → Fin D} {i : Fin D} : i ∈ used a ↔ ∃ x, a x = i := by simp [used]

theorem image_onto (s : Finset (Fin D)) (a : Onto A s.card) :
    used (embed s ∘ a.val) = s := by
  ext i
  rw [mem]
  constructor
  · rintro ⟨x,rfl⟩
    exact (s.equivFin.symm (a.val x)).property
  intro hi
  obtain ⟨x,e⟩ := a.property (s.equivFin ⟨i,hi⟩)
  exact ⟨x,by simp [e,embed]⟩

def restrictTo (s : Finset (Fin D)) (a : {a : A → Fin D // used a = s}) : A → s :=
  fun i => ⟨a.val i,by
    have hi : a.val i ∈ used a.val := mem.mpr ⟨i,rfl⟩
    rwa [a.property] at hi⟩

theorem restrict_onto (s : Finset (Fin D)) (a : {a : A → Fin D // used a = s}) :
    Surjective (restrictTo s a) := by
  intro i
  have hi : i.val ∈ used a.val := by rw [a.property]; exact i.property
  obtain ⟨x,hx⟩ := mem.mp hi
  exact ⟨x,Subtype.ext hx⟩

def assign (A : Type) [Fintype A] (s : Finset (Fin D)) :
    Onto A s.card ≃ {a : A → Fin D // used a = s} where
  toFun a := ⟨embed s ∘ a.val,image_onto s a⟩
  invFun a := ⟨s.equivFin ∘ restrictTo s a,s.equivFin.surjective.comp (restrict_onto s a)⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact s.equivFin.apply_symm_apply (a.val i)
  right_inv a := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (s.equivFin.symm_apply_apply (restrictTo s a i))

variable [DecidableEq A] [DecidableEq B]

theorem by_size (D : ℕ) (f : ℕ → ℂ) :
    (∑ s : Finset (Fin D), f s.card) =
      ∑ r ∈ range (D+1), (D.choose r:ℂ)*f r := by
  have e : (univ : Finset (Fin D)).powerset = univ := by ext; simp
  rw [← e,Finset.sum_powerset]
  simp only [Finset.sum_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

def ontoSum (F : ∀ d, (A → Fin d) → (B → Fin d) → ℂ) (r : ℕ) :=
  ∑ a : Onto A r, ∑ b : Onto B r, F r a.val b.val

theorem count (D : ℕ) (F : ∀ d, (A → Fin d) → (B → Fin d) → ℂ)
    (zero : ∀ a b, used a ≠ used b → F D a b = 0)
    (rename : ∀ r (e : Fin r → Fin D), Injective e →
      ∀ a b, F D (e ∘ a) (e ∘ b) = F r a b) :
    (∑ a, ∑ b, F D a b) = ∑ r ∈ range (D+1), (D.choose r:ℂ)*ontoSum F r := by
  rw [← by_size,← Fintype.sum_fiberwise (used (A := A))]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ontoSum
  rw [← Equiv.sum_comp (assign A s)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fintype.sum_fiberwise (used (A := B)),sum_eq_single_of_mem s (mem_univ _)]
  · rw [← Equiv.sum_comp (assign B s)]
    exact Finset.sum_congr rfl (fun b _ =>
      rename _ (embed s) (embed_inj s) a.val b.val)
  intro t _ ht
  apply Fintype.sum_eq_zero
  intro b
  apply zero
  rw [((assign A s) a).property,b.property]
  exact ht.symm

end
end Theory.ColourSupport
