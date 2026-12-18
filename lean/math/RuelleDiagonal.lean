import math.RuelleBands

/-!
# The coincidence diagonal has zero weight

Resolve two slots into a common velocity grid. Only terms with coincident
cell indices can survive. They are orthogonal and their total squared
norm is bounded by the largest cell mass in the first slot times the
total mass in the second.
-/
namespace Theory.Ruelle
open DiagonalEnergy ExchangeSpace WordTensor FockSlices
open scoped InnerProductSpace
noncomputable section

theorem norm_blocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : ℕ → E) (n : ℕ) (h : ∀ k j, k ≠ j → ⟪f k, f j⟫_ℂ = 0) :
    ‖∑ k ∈ Finset.range n, f k‖^2 = ∑ k ∈ Finset.range n, ‖f k‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [inner_sum, Finset.sum_eq_single_of_mem k hk (fun j _ hj => h k j (Ne.symm hj)),
    inner_self_eq_norm_sq]

namespace Bands
variable {I M : Type*} {vel : I → Set Velocity} {v : I → Space M} (B : Bands vel v)

def diag (a b : I) (z : Full M) (n k : ℕ) :=
  bilinear (B.block a n k) (bilinear (B.block b n k) z)

theorem diag_norm (a b : I) (z : Full M) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ k ∈ Finset.range n, ‖B.block a n k‖ ≤ ε) :
    ‖∑ k ∈ Finset.range n, B.diag a b z n k‖ ≤ ε * (‖v b‖ * ‖z‖) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [norm_blocks _ _ (fun k j h => ?_)]
  · have hsum := norm_blocks (B.block b n) n (fun _ _ => B.orthogonal b hn)
    rw [B.sum b hn] at hsum
    rw [mul_pow, mul_pow, hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    change ‖extend (B.block a n k) (extend (B.block b n k) z)‖ ^ 2 ≤ _
    rw [norm_front, norm_front, mul_pow, mul_pow]
    gcongr
    exact hd k hk
  · change ⟪prepend (B.block a n k) _, prepend (B.block a n j) _⟫_ℂ = 0
    rw [WordTensor.product, B.orthogonal a hn h, zero_mul]

include B in
theorem erase_pair (a b : I) (z x : Full M)
    (h : ∀ i j, vel i ⊆ vel a → vel j ⊆ vel b → Apart (vel i) (vel j) →
      ⟪bilinear (v i) (bilinear (v j) z), x⟫_ℂ = 0) :
    ⟪bilinear (v a) (bilinear (v b) z), x⟫_ℂ = 0 := by
  let C := ‖v b‖ * ‖z‖ * ‖x‖
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (ε : ℝ) (hε : 0 < ε) :
      ‖⟪bilinear (v a) (bilinear (v b) z), x⟫_ℂ‖ ≤ ε * C := by
    obtain ⟨n, hn, hd⟩ := B.small a ε hε
    have he : ⟪bilinear (v a) (bilinear (v b) z), x⟫_ℂ =
        ⟪∑ k ∈ Finset.range n, B.diag a b z n k, x⟫_ℂ := by
      rw [← B.sum a hn, ← B.sum b hn, map_sum, sum_apply, sum_inner,
        sum_inner]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [map_sum, sum_apply, map_sum, sum_inner,
        Finset.sum_eq_single_of_mem k hk]
      · rfl
      · intro j _ hj
        exact B.lift_pair a b hn (fun u w => ⟪bilinear u (bilinear w z), x⟫_ℂ)
          (by fun_prop) h (Ne.symm hj)
    rw [he]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (B.diag_norm a b z hn hε hd) (norm_nonneg x)).trans_eq
        (mul_assoc ..))
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  have hb := bound _ (div_pos hp (show 0 < C+1 by positivity))
  have hl := mul_lt_mul_of_pos_left (show C < C+1 by linarith) (div_pos hp (show 0 < C + 1 by positivity))
  rw [div_mul_cancel₀ _ (by positivity)] at hl
  exact (not_lt_of_ge hb) hl

end Bands
end
end Theory.Ruelle
