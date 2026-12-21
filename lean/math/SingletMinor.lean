import math.SingletTransfer

/-!
# Determinant relations in the singlet sector

Antisymmetrize the second legs of k bilocal insertions. Each colour
assignment with repeated values cancels separately. This gives exact
null vectors when fewer than k colours are available, for arbitrary
constituent packets.
-/
namespace Theory.SingletMinor
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters Equiv
open SingletPackets (Coloured colour)
open scoped InnerProductSpace

variable {A B H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D k : ℕ}

theorem reorder [Fintype A] [Fintype B] (e : A ≃ B) (v : B → H) :
    packet (v ∘ e) = packet v := by
  have aux {n m : ℕ} (p : Fin n ≃ A) (q : Fin m ≃ B) (h : n = m) :
      sym ((v ∘ e) ∘ p) = sym (v ∘ q) := by
    subst m
    let σ := (p.trans e).trans q.symm
    have eq : (v ∘ e) ∘ p = (v ∘ q) ∘ σ := by
      funext i
      simp [σ]
    rw [eq,BosonPermanent.swap]
  exact aux (Fintype.equivFin A).symm (Fintype.equivFin B).symm (Fintype.card_congr e)

abbrev Slots (k : ℕ) := Legs (Fin k)

def move (σ : Perm (Fin k)) : Perm (Slots k) where
  toFun i := (if i.2 = 0 then i.1 else σ i.1,i.2)
  invFun i := (if i.2 = 0 then i.1 else σ.symm i.1,i.2)
  left_inv i := by apply Prod.ext <;> by_cases h : i.2 = 0 <;> simp [h]
  right_inv i := by apply Prod.ext <;> by_cases h : i.2 = 0 <;> simp [h]

def sign (σ : Perm (Fin k)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

def legs (v : Slots k → H) (σ : Perm (Fin k)) := v ∘ move σ

def vector (D : ℕ) (v : Slots k → H) : Fock (Coloured D H) := relation D sign (legs v)

theorem component_swap (v : Slots k → H) (a : Fin k → Fin D) (i j : Fin k)
    (h : a i = a j) (σ : Perm (Fin k)) :
    component (legs v (σ * Equiv.swap i j)) a = component (legs v σ) a := by
  have same (b : Fin k) : a (Equiv.swap i j b) = a b := by
    by_cases hi : b = i
    · simp [hi,h]
    by_cases hj : b = j
    · simp [hj,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  unfold component
  rw [← reorder (move (Equiv.swap i j)) (fun b => colour (tag a b) (legs v σ b))]
  congr 1
  funext b
  by_cases hb : b.2 = 0 <;> simp [move,tag,legs,hb,same]

theorem cancel (v : Slots k → H) (a : Fin k → Fin D) (h : ¬ Function.Injective a) :
    (∑ σ : Perm (Fin k), sign σ • component (legs v σ) a) = 0 := by
  obtain ⟨i,j,hij,d⟩ := Function.not_injective_iff.mp h
  let p := Equiv.mulRight (Equiv.swap i j)
  let f (σ : Perm (Fin k)) := sign σ • component (legs v σ) a
  have neg (σ : Perm (Fin k)) : f (p σ) = -f σ := by
    change sign (σ * Equiv.swap i j) • component (legs v (σ * Equiv.swap i j)) a = -f σ
    rw [component_swap v a i j hij]
    simp [sign,Perm.sign_swap d,f]
  have e := Equiv.sum_comp p f
  simp only [neg,Finset.sum_neg_distrib] at e
  have z : (2:ℂ) • (∑ σ, f σ) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem below (h : D < k) (v : Slots k → H) : vector D v = 0 := by
  simp only [vector,relation,raw,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_eq_zero
  intro a
  exact cancel v a fun ha => h.not_ge (by simpa using Fintype.card_le_of_injective a ha)

end
end Theory.SingletMinor
