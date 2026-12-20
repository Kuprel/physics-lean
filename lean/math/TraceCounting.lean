import math.TraceSpectrum

/-!
# The recursion in the rank

Split an occupation list by whether the last mode is empty. An
occupied last mode can be reduced by one, lowering the energy by
exactly the new rank.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open Finsupp
variable {n p : ℕ}

theorem count_zero (n : ℕ) : count n 0 = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0,map_zero _⟩,fun a => Subtype.ext ?_⟩
  ext i
  change a.val i = 0
  by_contra h
  have w : size i ≤ 0 := (le_weight_of_ne_zero' size h).trans_eq a.property
  unfold size at w
  omega

theorem count_one (p : ℕ) : count 1 p = if p = 0 then 1 else 0 := by
  split
  next h => rw [h,count_zero]
  next h =>
    have : IsEmpty (Shell 1 p) := by
      constructor
      intro a
      have z : a.val = 0 := by ext i; exact Fin.elim0 i
      exact h (a.property.symm.trans (by rw [z,charge,map_zero]))
    exact Nat.card_of_isEmpty

def pad (a : Shell (n+1) p) : Shell (n+2) p := by
  refine ⟨embDomain Fin.castSuccEmb a.val,?_⟩
  rw [charge,weight_apply,sum_embDomain]
  exact a.property

theorem pad_injective : Function.Injective (pad (n := n) (p := p)) :=
  fun _ _ h => Subtype.ext (embDomain_injective Fin.castSuccEmb (congrArg Subtype.val h))

theorem pad_empty (a : Shell (n+1) p) : (pad a).val (Fin.last n) = 0 := by
  apply embDomain_of_notMem_range
  rintro ⟨i,e⟩
  have w := congrArg Fin.val e
  change i.val = n at w
  omega

theorem pad_onto (a : Shell (n+2) p) (h : a.val (Fin.last n) = 0) :
    ∃ b : Shell (n+1) p, pad b = a := by
  have e : a.val ∈ Set.range (embDomain (Fin.castSuccEmb (n := n))) := by
    apply (mem_range_embDomain_iff _ _).mpr
    intro i hi
    induction i using Fin.lastCases with
    | last => exact absurd h (mem_support_iff.mp hi)
    | cast i => exact ⟨i,rfl⟩
  obtain ⟨b,hb⟩ := e
  have j := a.property
  rw [← hb,charge,weight_apply,sum_embDomain] at j
  exact ⟨⟨b,j⟩,Subtype.ext hb⟩

theorem count_stable (h : p < n+2) : count (n+2) p = count (n+1) p := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective pad ⟨pad_injective,fun a => pad_onto a ?_⟩
  by_contra ne
  have k : n+2 ≤ p := (le_weight_of_ne_zero' size ne).trans_eq a.property
  omega

def excite (h : n+2 ≤ p) (a : Shell (n+2) (p-(n+2))) : Shell (n+2) p := by
  refine ⟨a.val + (single (Fin.last n) 1 : Counts (n+2)),?_⟩
  rw [charge,map_add,weight_single,one_smul,← charge,a.property]
  exact Nat.sub_add_cancel h

theorem excite_not_pad (h : n+2 ≤ p) (a : Shell (n+1) p) (b : Shell (n+2) (p-(n+2))) :
    pad a ≠ excite h b := by
  intro e
  have h' := pad_empty a
  rw [e] at h'
  simp [excite] at h'

theorem split_modes (h : n+2 ≤ p) :
    Function.Bijective (Sum.elim (pad (n := n) (p := p)) (excite h)) := by
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (pad_injective e)
    · exact (excite_not_pad h a b e).elim
    · exact (excite_not_pad h b a e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (add_right_cancel
        (show a.val + (single (Fin.last n) 1 : Counts (n+2)) = b.val + (single (Fin.last n) 1 : Counts (n+2)) from
          congrArg Subtype.val e)))
  · intro a
    by_cases z : a.val (Fin.last n) = 0
    · obtain ⟨b,hb⟩ := pad_onto a z
      exact ⟨Sum.inl b,hb⟩
    · have e : charge (a.val - (single (Fin.last n) 1 : Counts (n+2))) + (n+2) = p :=
        (weight_sub_single_add (w := size) z).trans a.property
      exact ⟨Sum.inr ⟨_,Nat.eq_sub_of_add_eq e⟩,Subtype.ext (sub_add_single_one_cancel z)⟩

theorem count_split (h : n+2 ≤ p) :
    count (n+2) p = count (n+1) p + count (n+2) (p-(n+2)) := by
  unfold count
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective _ (split_modes h)).symm

theorem first_difference (n : ℕ) : count (n+2) (n+2) = count (n+1) (n+2) + 1 := by
  rw [count_split le_rfl,Nat.sub_self,count_zero]

end
end Theory.MatrixOscillator.TraceBasis
