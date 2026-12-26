import math.D3Column

/-!
# One-column alternants

Multiplication by the kth elementary symmetric polynomial raises k
distinct occupied levels by one. From the filled sea only the top
k can be raised without collision. Thus the one-brane configuration
is the elementary symmetric polynomial times the vacuum.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Finset MatrixOscillator MatrixOscillator.Slater MvPolynomial

variable {N k : ℕ}

def bump (s : Levels N) (t : Finset (Fin N)) (i : Fin N) :=
  if i ∈ t then s i + 1 else s i

theorem bump_product (s : Levels N) (t : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    Slater.product (bump s t) σ = (∏ i ∈ t, X (σ i)) * Slater.product s σ := by
  rw [Slater.product,Slater.product,← prod_ite_mem_eq t (fun i => X (σ i) : Fin N → MatrixOscillator.Poly (Fin N)),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases e : i ∈ t <;> simp [bump,e,pow_succ']

theorem vertical (s : Levels N) (k : ℕ) :
    esymm (Fin N) ℂ k * det s = ∑ t ∈ powersetCard k univ, det (bump s t) := by
  rw [expansion,Finset.mul_sum]
  simp_rw [expansion]
  rw [Finset.sum_comm (s := powersetCard k univ)]
  apply sum_congr rfl
  intro σ _
  rw [← rename_esymm (Fin N) ℂ k σ,esymm,map_sum,sum_mul]
  apply sum_congr rfl
  intro t _
  simp only [map_prod,rename_X,bump_product,Units.smul_def,mul_smul_comm]

theorem upper {t : Finset (Fin N)} (h : Function.Injective (bump (base N) t))
    {i j : Fin N} (e : i ∈ t) (u : i ≤ j) : j ∈ t := by
  by_contra ne
  have p : StrictMono (bump (base N) t) := by
    intro a b hab
    apply lt_of_le_of_ne _ (h.ne hab.ne)
    have l : a.val < b.val := hab
    unfold bump base
    split_ifs <;> omega
  have jlt : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne u (fun eq => ne (eq ▸ e)))
  have d (m : ℕ) (a : Fin N) (s : a.val = i.val+m) : a ∈ t := by
    induction m generalizing a with
    | zero => exact (show a = i from Fin.ext s).symm ▸ e
    | succ m ih =>
      let b : Fin N := ⟨i.val+m,by omega⟩
      by_contra out
      have q : b.val+1 = a.val := by dsimp [b]; omega
      have r := p (show b < a from Fin.lt_def.mpr (by omega))
      rw [bump,bump,ite_eq_left (ih b rfl),ite_eq_right out,base] at r
      omega
  exact ne (d (j.val-i.val) j (by omega))

def tailSet (N k : ℕ) := univ.filter (fun i : Fin N => N-k ≤ i.val)

theorem tail_card (h : k ≤ N) : (tailSet N k).card = k := by
  by_cases d : k = 0
  · subst k
    have e : tailSet N 0 = ∅ := by ext i; simp [tailSet]
    rw [e,card_empty]
  let i : Fin N := ⟨N-k,by omega⟩
  have e : tailSet N k = Ici i := by
    ext j
    simp only [tailSet,mem_filter,mem_univ,true_and,mem_Ici]
    rfl
  rw [e,Fin.card_Ici]
  dsimp [i]
  omega

theorem allowed_set (h : k ≤ N) {t : Finset (Fin N)} (d : t.card = k)
    (e : Function.Injective (bump (base N) t)) : t = tailSet N k := by
  apply eq_of_subset_of_card_le _ ((tail_card h).trans d.symm).le
  intro i hi
  have v : Ici i ⊆ t := fun _ hj => upper e hi (mem_Ici.mp hj)
  have u := card_le_card v
  rw [Fin.card_Ici,d] at u
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem elementary (h : k ≤ N) :
    expand N (columnTable N k h) = esymm (Fin N) ℂ k * sea N := by
  rw [← ground_det,vertical,columnTable,expand_ket,state,
    sum_eq_single_of_mem (tailSet N k) (mem_powersetCard.mpr ⟨subset_univ _,tail_card h⟩)]
  · apply congrArg det
    funext i
    simp [column_levels,bump,base,tailSet]
  intro t ht ne
  by_cases e : Function.Injective (bump (base N) t)
  · exact (ne (allowed_set h (mem_powersetCard.mp ht).2 e)).elim
  unfold Function.Injective at e
  push Not at e
  obtain ⟨i,j,u,d⟩ := e
  exact collision d u

end
end Theory.Giant.Sea
