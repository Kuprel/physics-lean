import math.WallDisplacement

/-!
# Prescribing the wall width before the period and cutoff

Use an integer multiple k of rounded-up square root time. A smaller
odd detector can be centered in this slab. If it captures fraction ε,
some two neighbors differ by enough to retain ε/(4N²) in the
contrast score, with Nε ≥ 4. Neither N nor k varies with the box.
-/
namespace Theory.WallScale
noncomputable section
set_option autoImplicit false

def width (k : ℕ) (t : ℝ) : ℕ := k * ⌈Real.sqrt t⌉₊

variable {k w N : ℕ} {t D : ℝ}

theorem positive (p : 0 < k) (q : 0 < t) : 0 < width k t :=
  Nat.mul_pos p (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr q))

theorem covers (p : 0 < D) (h : (2*(w:ℝ))^2 ≤ D*t) :
    w ≤ width ⌈Real.sqrt D⌉₊ t := by
  have e := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul p.le] at e
  have j := mul_le_mul (Nat.le_ceil (Real.sqrt D)) (Nat.le_ceil (Real.sqrt t))
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  unfold width
  exact_mod_cast (show (w:ℝ) ≤ (⌈Real.sqrt D⌉₊:ℝ)*⌈Real.sqrt t⌉₊ by linarith)

theorem budget (k : ℕ) (q : 1 ≤ t) :
    (2*(2*(width k t:ℝ)))^2 ≤ 64*(k:ℝ)^2*t := by
  have j := Nat.ceil_lt_add_one (Real.sqrt_nonneg t)
  have r : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr q
  have a : (⌈Real.sqrt t⌉₊:ℝ) ≤ 2*Real.sqrt t := by linarith
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ t)] at v
  rw [width,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (k:ℝ))]

theorem number {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ 4 ≤ (N:ℝ)*ε := by
  exact ⟨⌈4/ε⌉₊,Nat.ceil_pos.mpr (by positivity),(div_le_iff₀ h).mp (Nat.le_ceil _)⟩

theorem neighbor {V A ε : ℝ} (a : ℕ → ℝ) (p : 0 < V) (e : 0 ≤ A)
    (d : 0 < N) (n : 4 ≤ (N:ℝ)*ε) (v : ε*V ≤ 2*a 0 - A)
    (s : 4 * ∑ i : Fin N, a i ≤ 4*V + (N:ℝ)*A) :
    ∃ j : ℕ, j+1 < N ∧ ε/(4*(N:ℝ)^2)*V ≤
      2*(1/(2*(N:ℝ)))*(a j - a (j+1)) - (1/(2*(N:ℝ)))^2*A := by
  obtain ⟨i,h,u⟩ := WallDisplacement.drop a p e n v s
  have y : 0 < (N:ℝ) := by exact_mod_cast d
  have g : 0 < ε := pos_of_mul_pos_right (by linarith : 0 < N*ε) y.le
  have k : ∃ j < i.val, ε*V + A ≤ 4*N*(a j - a (j+1)) := by
    by_contra! b
    have z := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr h.ne')
      (fun j r => b j (Finset.mem_range.mp r))
    rw [← Finset.mul_sum,Finset.sum_range_sub',Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] at z
    have l : (i.val:ℝ)*(ε*V+A) ≤ N*(ε*V+A) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
    linarith only [z,l,mul_le_mul_of_nonneg_left u y.le]
  obtain ⟨j,hj,t⟩ := k
  refine ⟨j,lt_of_le_of_lt hj i.isLt,?_⟩
  field_simp
  linarith only [t]

end
end Theory.WallScale
