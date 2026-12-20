import math.DropletAffineComparison

/-!
# An obstruction beyond all inverse powers

At every even incoming charge the projection tail puts the matrix
power strictly above the shared algebraic expression. Conditioning
on nested circles can only decrease the bulk result. In particular
agreement through all orders coexists with strict disagreement on
an infinite sequence at exactly half charge.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology

variable {N k : ℕ}

theorem choose_bound (d : 0 < k) (h : k+1 ≤ N) :
    ((N+1).choose (k+1):ℝ) < ((N:ℝ)+1) * ((N+1).choose k:ℝ) := by
  have t := Nat.choose_succ_right_eq (N+1) k
  have b : (N+1).choose (k+1) ≤ (N+1).choose k * ((N+1)-k) := by
    rw [← t]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have c := Nat.mul_lt_mul_of_pos_left (show (N+1)-k < N+1 by omega)
    (Nat.choose_pos (show k ≤ N+1 by omega))
  rw [mul_comm ((N:ℝ)+1)]
  exact_mod_cast b.trans_lt c

theorem tail_sign (d : 0 < k) (h : k+1 ≤ N) (e : Even (k+1)) :
    (1+(N:ℝ)⁻¹)*topTerm N k + topTerm N (k+1) < 0 := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have g : 0 < (1+(N:ℝ)⁻¹)*((N+1).choose k:ℝ) - (N:ℝ)⁻¹*((N+1).choose (k+1):ℝ) := by
    apply sub_pos.mpr
    field_simp
    linarith [choose_bound d h]
  have a : Odd k := Nat.odd_iff.mpr (by rw [Nat.even_iff] at e; omega)
  rw [topTerm,topTerm,pow_succ,a.neg_pow]
  linear_combination ((N:ℝ)⁻¹)^k * g

theorem above_one (d : 2 ≤ k) (h : k ≤ N) (e : Even k) :
    1 < correction N k 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1+1 := ⟨k-2,by omega⟩
  rw [correction,one_lt_div (survival_positive h (by omega)),
    retained_step h,retained_step (show j+1 ≤ N by omega),show j+1+1-2 = j by omega]
  linear_combination tail_sign (show 0 < j+1 by omega) h e

theorem trace_two_pos (d : 2 ≤ k) (h : k ≤ N) : 0 < tracePower N k 2 := by
  have n : 0 < N := by omega
  rw [tracePower,numerator,Flux.quadratic_shape (Flux.cell_pos n),scaled_eq n h,Flux.cell,
    ← light_eq le_rfl (d.trans h)]
  have b := light_pos le_rfl (d.trans h)
  positivity

theorem affine_strict (d : 2 ≤ k) (h : k ≤ N) (e : Even k) :
    ‖Affine.calibrated N k‖^2 < ‖extremal N k 2‖^2 := by
  have n : 0 < N := by omega
  rw [affine_split h d,exact_split h d le_rfl]
  apply mul_lt_mul_of_pos_left _ (trace_two_pos d h)
  exact lt_of_le_of_lt ((div_le_one (Flux.Position.share_pos n _)).mpr
    (Flux.Position.share_anti n _ _)) (above_one d h e)

theorem even_half (j : ℕ) (p : 0 < j) :
    ‖Affine.calibrated (4*j) (2*j)‖^2 < ‖extremal (4*j) (2*j) 2‖^2 :=
  affine_strict (by omega) (by omega) ⟨j,by omega⟩

end
end Theory.Giant.Sea.FiniteRank
