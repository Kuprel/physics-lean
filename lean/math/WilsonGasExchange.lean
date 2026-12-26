import math.WilsonMarkedExchange
import math.WilsonCoverCut
import math.WilsonExchangeSum

/-!
# Exponential locality of a cross-product of marked gases

Agreement in a ball cancels every pair of low total support cost.
Neither a uniform lower bound on the gas nor positivity of its
individual activities is assumed.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Finset
open scoped Classical

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {S A : I → Finset X} {D E : Finset X} {b c : Finset I}

open Real
variable {ρ : X → ℕ} {R n : ℕ} {L : I → ℕ}
  {a B C : ℝ} {f g u v : I → ℂ}


def total (L : I → ℕ) (b : Finset I) := ∑ i ∈ b, L i

omit [DecidableEq I] in
theorem total_exp (L : I → ℕ) (a : ℝ) (b : Finset I) :
    exp (a * total L b) = ∏ i ∈ b, exp (a * L i) := by
  rw [total,Nat.cast_sum,mul_sum,exp_sum]

omit [DecidableEq I] in
theorem ordinary_weight (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (D : Finset X) :
    Weighted (total L) a 1 (ordinary S A D f) := by
  let F (b : Finset I) := bill (total L) a (ordinary S A D f) b
  have e (b) (h : F b ≠ 0) : Exact A D b ∧ ‖F b‖ ≤ ∏ i ∈ b, bill L a f i := by
    have r : Covers S A D b := by
      by_contra m
      simp [F,bill,ordinary,m] at h
    refine ⟨⟨fun i y j z t => (r.1 y z t).mono (d i) (d j),r.2⟩,?_⟩
    rw [Real.norm_of_nonneg (show 0 ≤ F b from bill_pos b)]
    simp only [F,bill,ordinary,ite_eq_left r,total_exp,norm_prod,prod_mul_distrib,le_refl]
  have r := exact_series p bill_pos q e
  have z (b) : ‖F b‖ = F b := Real.norm_of_nonneg (bill_pos _)
  simp only [z] at r
  exact r

theorem inserted_weight (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (w : Weighted L a B u) (D : Finset X) :
    Weighted (total L) a B (inserted S A D f u) := by
  let F (b : Finset I) := bill (total L) a (inserted S A D f u) b
  have e (b) (h : F b ≠ 0) : Exact A D b ∧
      ‖F b‖ ≤ ∑ i ∈ b, bill L a u i * ∏ j ∈ b.erase i, bill L a f j := by
    have r : Covers S A D b := by
      by_contra m
      simp [F,bill,inserted,m] at h
    refine ⟨⟨fun i y j z t => (r.1 y z t).mono (d i) (d j),r.2⟩,?_⟩
    rw [Real.norm_of_nonneg (show 0 ≤ F b from bill_pos b)]
    simp only [F,bill,inserted,ite_eq_left r,marked]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i r
    rw [total_exp,← mul_prod_erase _ (fun j => exp (a*L j)) r,norm_mul,norm_prod,
      prod_mul_distrib]
    exact le_of_eq (by ring)
  have r := marked_series p bill_pos q bill_pos w.1 e
  have z (b) : ‖F b‖ = F b := Real.norm_of_nonneg (bill_pos _)
  simp only [z] at r
  exact ⟨r.1,r.2.trans w.2⟩


theorem gas_difference (d : ∀ i, A i ⊆ S i) (p : ∀ i, (A i).Nonempty)
    (q : Paid A (bill L a f)) (t : Paid A (bill L a g))
    (w : Weighted L a B u) (y : Weighted L a C v) (k : 0 ≤ a)
    (r : 0 < R) (h : ∀ i, ∀ x ∈ S i, ∀ z ∈ S i, ρ z ≤ ρ x + L i * R)
    (e : ∀ x, ρ x < n*R → (x ∈ D ↔ x ∈ E))
    (l : ∀ i, (∀ x ∈ S i, ρ x < n*R) → f i = g i ∧ u i = v i)
    (o : ∀ i, (∀ x ∈ S i, 0 < ρ x) → u i = 0 ∧ v i = 0) :
    ‖(∑' b, inserted S A D f u b)*(∑' c, ordinary S A E g c) -
      (∑' b, ordinary S A D f b)*(∑' c, inserted S A E g v c)‖ ≤
        exp (-a*n)*(B+C) := by
  obtain ⟨cuts,c⟩ := select_cuts n r h
  apply pair_exchange (ordinary_weight d p q D) (ordinary_weight d p t E)
    (inserted_weight d p q w D) (inserted_weight d p t y E) k (exchange cuts)
  · exact fun b c => swap_cost L (cuts (b ∪ c)) b c
  intro b j m
  obtain ⟨v,z,_,s⟩ := c b j m
  apply exchange_marked d s (fun x i => e x (lt_of_le_of_lt i z))
  · intro i g f
    exact l i fun x a => lt_of_le_of_lt ((s i g x a).mp f) z
  intro i g f
  apply o i
  intro x a
  have q : ¬ ρ x ≤ v := mt (s i g x a).mpr f
  omega


end
end Theory.WilsonPacking
