import math.SingletLoops
import math.SingletLimit

/-!
# An exact polynomial in inverse colour

A contraction with r closed lines contributes the monomial of degree
k−r. Its weight is the product of the uncoloured propagators, including
multiplicity, with no alternating correction. The proof sums over all
colour choices before summing over contractions.
-/
namespace Theory.SingletLoops
noncomputable section
set_option autoImplicit false
open SingletClusters SingletMinor SingletLeading BosonPermanent
open scoped Classical InnerProductSpace ComplexConjugate

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (g : Legs A → Legs B → ℂ) (e : Legs A ≃ Legs B)

def value : ℂ := ∏ i, g i (e i)

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem monochrome (D : ℕ) (a : A → Fin D) (b : B → Fin D) :
    (∏ i, if tag a i = tag b (e i) then g i (e i) else 0) =
      if agrees e a b then value g e else 0 := by
  by_cases h : agrees e a b
  · rw [ite_eq_left h,value]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  rw [ite_eq_right h]
  obtain ⟨i,u⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right u)

theorem lines (D : ℕ) :
    (∑ a : A → Fin D, ∑ b : B → Fin D, if agrees e a b then value g e else 0) =
      (D:ℂ)^loops e * value g e := by
  let P := fun z : (A → Fin D) × (B → Fin D) => agrees e z.1 z.2
  let f := fun z => if P z then value g e else 0
  change (∑ a, ∑ b, f (a,b)) = _
  rw [← Fintype.sum_prod_type,← Fintype.sum_subtype_add_sum_subtype P]
  have yes (i : {z // P z}) : f i.val = value g e := ite_eq_left i.property
  have no (i : {z // ¬ P z}) : f i.val = 0 := ite_eq_right i.property
  simp only [yes,no,Finset.sum_const,Finset.card_univ,mul_zero,add_zero,nsmul_eq_mul]
  change (Fintype.card (Paint e D):ℂ) * _ = _
  rw [count,Nat.cast_pow]

theorem uncoloured (D : ℕ) :
    (∑ a, ∑ b, term g D a b) = ∑ u, (D:ℂ)^loops u * value g u := by
  simp only [term,contractions,monochrome]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := B → Fin D))
    (t := Finset.univ (α := Legs A ≃ Legs B))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => lines g u D

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D k : ℕ}

theorem pair (D : ℕ) (x : Legs A → H) (y : Legs B → H) :
    ⟪raw D x, raw D y⟫_ℂ = ∑ u, (D:ℂ)^loops u * value (propagator x y) u := by
  rw [← uncoloured,raw,raw,sum_inner]
  simp only [inner_sum,component_inner]

abbrev Wick (k : ℕ) := Equiv.Perm (Slots k)

def deficit (u : Wick k) := k - loops u

theorem upper (u : Wick k) : loops u ≤ k := by simpa using le_left u

theorem strict (u : Wick k) (p : 0 < k) : deficit u < k := by
  have : Nonempty (Fin k) := ⟨⟨0,p⟩⟩
  exact Nat.sub_lt p (pos u)

def series (x y : Slots k → H) (t : ℂ) : ℂ :=
  ∑ u : Wick k, t ^ deficit u * value (propagator x y) u

theorem exact_gram (d : 0 < D) (x y : Slots k → H) :
    ⟪scaled D x,scaled D y⟫_ℂ = series x y (D:ℂ)⁻¹ := by
  rw [scaled,scaled,inner_smul_left,inner_smul_right,assemble_inner,pair,← mul_assoc,
    map_pow,← mul_pow,weight_sq,series,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc,deficit,inv_pow,inv_pow,pow_sub₀ _ (by exact_mod_cast d.ne') (upper u)]
  have b : (D:ℂ) ≠ 0 := by exact_mod_cast d.ne'
  field_simp

end
end Theory.SingletLoops
