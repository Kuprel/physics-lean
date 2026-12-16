import FromAxioms.MassiveGreen

/-!
# A two-dimensional lattice variation inequality

Average along a row and a column separately. Their product controls
the square at the crossing. The factors of the mesh are retained, so
the constant is independent of the number of sites.
-/
namespace FromAxioms.GridVariation
open QuarticLattice MassiveGreen Finset
noncomputable section
variable {N : ℕ} [NeZero N]

open scoped Fin.CommRing in
private theorem row (f : Fin N → ℝ) (i j : Fin N) :
    f i ≤ f j + ∑ k, |f (k+1) - f k| := by
  let g (k : ℕ) := f ((k:Fin N)+j)
  have e : ∑ k ∈ range (i-j).val, (g (k+1) - g k) = f i - f j := by
    rw [sum_range_sub]
    simp [g]
  rw [← sub_le_iff_le_add',← e]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  have a := sum_le_sum_of_subset_of_nonneg
    (range_mono (i-j).isLt.le)
    (f := fun k => |g (k+1)-g k|) (fun _ _ _ => abs_nonneg _)
  refine a.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun k => |g (k+1)-g k|) N]
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ (fun k => ?_)
  simp only [g,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self,Equiv.coe_addRight]
  rw [add_right_comm]

theorem point {d : ℝ} (hd : 1 ≤ (N:ℝ)*d) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Fin N) :
    f i ≤ d * (∑ j, f j) + ∑ k, |f (k+1)-f k| := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)
  have h := sum_le_sum (s := univ) (fun j _ => row f i j)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  rw [mul_add,← mul_assoc]
  exact h.trans (add_le_add (le_mul_of_one_le_left (sum_nonneg (fun j _ => hf j)) hd) le_rfl)

variable {n : ℕ}

def variation (f : Site n → ℝ) := ∑ e : Bond n, |diff f e|

private theorem lines (f : Site n → ℝ) :
    variation f = (∑ j : Axis n, ∑ i : Axis n, |f (i+1,j) - f (i,j)|) +
      ∑ i : Axis n, ∑ j : Axis n, |f (i,j+1) - f (i,j)| := by
  unfold variation
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two,Finset.sum_add_distrib,Fintype.sum_prod_type]
  conv_rhs => lhs; rw [sum_comm]
  simp [diff,nextSite,neighbor]

theorem square {d : ℝ} (hd : 1 ≤ (((n+1)*(n+1) : ℕ):ℝ)*d)
    (f : Site n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    d^2 * (∑ i, (f i)^2) ≤ (d^2 * (∑ i, f i) + d * variation f)^2 := by
  let a (j : Axis n) := d * (∑ i : Axis n, f (i,j)) +
    ∑ i : Axis n, |f (i+1,j)-f (i,j)|
  let b (i : Axis n) := d * (∑ j : Axis n, f (i,j)) +
    ∑ j : Axis n, |f (i,j+1)-f (i,j)|
  have ha (i j) : f (i,j) ≤ a j := point hd (fun k => f (k,j)) (fun _ => hf _) _
  have hb (i j) : f (i,j) ≤ b i := point hd (fun k => f (i,k)) (fun _ => hf _) _
  have c : (∑ i, (f i)^2) ≤ (∑ j, a j) * ∑ i, b i := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [Finset.sum_mul]
      exact sum_le_sum fun j _ => by
        rw [sq]
        exact mul_le_mul (ha i j) (hb i j) (hf _) ((hf _).trans (ha i j))
  let z := d * (∑ i, f i) + variation f
  have w : (∑ j, a j) ≤ z := by
    unfold a z
    rw [sum_add_distrib,← Finset.mul_sum,lines,Fintype.sum_prod_type,sum_comm
      (f := fun j i : Axis n => f (i,j))]
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have v : (∑ i, b i) ≤ z := by
    unfold b z
    rw [sum_add_distrib,← Finset.mul_sum,lines,Fintype.sum_prod_type]
    exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
  have h : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => (hf _).trans (hb i 0)
  have e : d^2 * (∑ i, f i) + d * variation f = d*z := by unfold z; ring
  rw [e,mul_pow,sq z]
  exact mul_le_mul_of_nonneg_left (c.trans (mul_le_mul w v h (h.trans v))) (sq_nonneg _)

end
end FromAxioms.GridVariation
