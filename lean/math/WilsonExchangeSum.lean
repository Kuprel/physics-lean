import math.WilsonCovers

/-!
# Quantitative cancellation in absolutely convergent series

Use the exchange as a permutation before bounding the tail.
The initial summability and the final estimate refer to sums of
absolute values with exponential weights.
-/

set_option autoImplicit false

namespace Theory.WilsonPacking
noncomputable section
open Real

variable {I J : Type*} {a b c : ℝ} {L : I → ℕ} {K : J → ℕ}
  {f g : I → ℂ} {h : J → ℂ}


def bill (L : I → ℕ) (a : ℝ) (f : I → ℂ) (i : I) := exp (a*L i) * ‖f i‖

def Weighted (L : I → ℕ) (a b : ℝ) (f : I → ℂ) :=
  Summable (bill L a f) ∧ (∑' i, bill L a f i) ≤ b

theorem bill_pos : 0 ≤ bill L a f := fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)

theorem Weighted.positive (x : Weighted L a b f) : 0 ≤ b :=
  (tsum_nonneg bill_pos).trans x.2

theorem Weighted.absolute (x : Weighted L a b f) (p : 0 ≤ a) :
    Summable (fun i => ‖f i‖) :=
  WilsonCovers.covered_absolute (f:=f) (L:=L) p x.1 (fun _ => le_rfl)

theorem Weighted.pair (x : Weighted L a b f) (y : Weighted K a c h) :
    Weighted (fun t : I × J => L t.1 + K t.2) a (b*c) (fun t => f t.1 * h t.2) := by
  have e : bill (fun t : I × J => L t.1 + K t.2) a (fun t => f t.1 * h t.2) =
      fun t => bill L a f t.1 * bill K a h t.2 := by
    funext t
    simp only [bill,Nat.cast_add,mul_add,exp_add,norm_mul]
    ring
  have k := x.1.mul_of_nonneg y.1 bill_pos bill_pos
  rw [Weighted,e]
  exact ⟨k,by
    rw [← x.1.tsum_mul_tsum y.1 k]
    exact mul_le_mul x.2 y.2 (tsum_nonneg bill_pos) x.positive⟩

theorem Weighted.sub (x : Weighted L a b f) (y : Weighted L a c g) :
    Weighted L a (b+c) (f-g) := by
  have e (i) : bill L a (f-g) i ≤ bill L a f i + bill L a g i := by
    simp only [bill,Pi.sub_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le
  have k := (x.1.add y.1).of_nonneg_of_le bill_pos e
  refine ⟨k,(k.tsum_le_tsum e (x.1.add y.1)).trans ?_⟩
  rw [x.1.tsum_add y.1]
  exact add_le_add x.2 y.2

theorem Weighted.permute (x : Weighted L a b f) (e : Equiv.Perm I) (z : ∀ i, L (e i) = L i) :
    Weighted L a b (f ∘ e) := by
  have h : bill L a (f ∘ e) = bill L a f ∘ e := by
    ext i
    simp only [bill,Function.comp_apply,z]
  rw [Weighted,h]
  exact ⟨e.summable_iff.mpr x.1,(e.tsum_eq _).trans_le x.2⟩

theorem Weighted.distant (x : Weighted L a b f) (p : 0 ≤ a) {n : ℕ}
    (e : ∀ i, L i < n → f i = 0) : ‖∑' i, f i‖ ≤ exp (-a*n) * b := by
  have t := x.absolute p
  apply (norm_tsum_le_tsum_norm t).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left x.2 (exp_pos _).le)
  rw [← tsum_mul_left]
  apply t.tsum_le_tsum _ (x.1.mul_left _)
  intro i
  by_cases j : L i < n
  · simp [bill,e i j]
  have z := mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ L i by exact_mod_cast le_of_not_gt j) p
  rw [bill,← mul_assoc,← exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (by linarith only [z]))

theorem exchange_sum (x : Weighted L a b f) (y : Weighted L a c g) (p : 0 ≤ a)
    {n : ℕ} (e : Equiv.Perm I) (z : ∀ i, L (e i) = L i) (t : ∀ i, L i < n → f i = g (e i)) :
    ‖(∑' i, f i) - ∑' i, g i‖ ≤ exp (-a*n) * (b+c) := by
  have k := y.permute e z
  have r := (x.sub k).distant p (n:=n) (fun i q => sub_eq_zero.mpr (t i q))
  simp only [Pi.sub_apply] at r
  rw [(x.absolute p).of_norm.tsum_sub (k.absolute p).of_norm] at r
  rw [← e.tsum_eq g]
  exact r


theorem pair_exchange {u v : I → ℂ} (x : Weighted L a 1 f) (y : Weighted L a 1 g)
    (r : Weighted L a b u) (s : Weighted L a c v) (p : 0 ≤ a)
    {n : ℕ} (e : Equiv.Perm (I × I))
    (z : ∀ i j, L (e (i,j)).1 + L (e (i,j)).2 = L i + L j)
    (t : ∀ i j, L i + L j < n → u i * g j = f (e (i,j)).1 * v (e (i,j)).2) :
    ‖(∑' i, u i)*(∑' j, g j) - (∑' i, f i)*(∑' j, v j)‖ ≤ exp (-a*n) * (b+c) := by
  have h := exchange_sum (r.pair y) (x.pair s) p (n:=n) e
    (fun ⟨i,j⟩ => z i j) (fun ⟨i,j⟩ => t i j)
  rw [tsum_mul_tsum_of_summable_norm (r.absolute p) (y.absolute p),
    tsum_mul_tsum_of_summable_norm (x.absolute p) (s.absolute p)]
  rwa [mul_one,one_mul] at h


end
end Theory.WilsonPacking
