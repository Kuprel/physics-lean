import math.WordWeights

/-!
# A factorial bound for arbitrary finite-colour words

Each Wick contraction is bounded by a product of leg norms. Inverse
colour powers can only reduce this majorant. The factor 2^k k!
in degree k absorbs the square root of the number of contractions.
-/
namespace Theory.WordWeights
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletClusters SingletLoops
open SingletMinor (Slots)
open scoped InnerProductSpace

def scale (k : ℕ) : ℝ := 2^k * k.factorial

theorem positive (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem factor_bound (k n : ℕ) :
    ((k+n).factorial:ℝ) ≤ 2^(k+n) * k.factorial * n.factorial := by
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k n).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))

theorem size (k : ℕ) : ((k*2).factorial:ℝ) ≤ scale k ^ 2 := by
  rw [mul_two]
  apply (factor_bound k k).trans_eq
  rw [scale,pow_add]
  ring

theorem cost_step (k n : ℕ) :
    (((k+1:ℕ):ℝ) * 2) * (1 + (k:ℝ)*2) * scale (k+n) ≤ scale (k+1+(n+1)) := by
  rw [show k+1+(n+1) = k+n+2 by omega,scale,scale,Nat.factorial_succ,
    Nat.factorial_succ,pow_add (2:ℝ) (k+n) 2]
  push_cast
  have h : ((k:ℝ)+1)*2 * (1+k*2) ≤ 4*((k:ℝ)+n+1+1)*(k+n+1) := by
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ 2^(k+n) * (k+n).factorial)]

theorem half_le : ‖(2:ℂ)⁻¹‖ ≤ 1 := by norm_num

variable {H K I : Type} {k : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : ℂ} {x : I → H} {f : Prep I → K}

theorem wick_bound (p : Slots k → I) (e : Wick k) :
    ‖value (propagator (x ∘ p) (x ∘ p)) e‖ ≤ weight x p ^ 2 := by
  rw [value,norm_prod]
  calc
    _ ≤ ∏ i, (‖x (p i)‖ * ‖x (p (e i))‖) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_inner_le_norm _ _)
    _ = _ := by rw [Finset.prod_mul_distrib,Equiv.prod_comp e (fun i => ‖x (p i)‖),weight,sq]

theorem base (s : Realizes t x f) (d : ‖t‖ ≤ 1) (p : Slots k → I) :
    ‖f ⟨k,p⟩‖ ≤ scale k * weight x p := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (positive _).le (nonneg _ _))).mp
  have e (v : K) : ‖v‖^2 = ‖⟪v,v⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  rw [e,s.same,kernel,norm_mul,norm_pow]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) half_le)).trans
  rw [series,mul_pow]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Wick k, weight x p ^ 2 := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) d)).trans (wick_bound p u)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp only [Wick,Slots,Legs,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (size k) (sq_nonneg _)

end
end Theory.WordWeights
