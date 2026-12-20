import math.D3Alignment
import math.D3TraceGap

/-!
# Exactly two aligned charges

A projected column and the single-particle part of the corresponding
trace define the same ray precisely in degrees two and three.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator
open scoped InnerProductSpace

variable {N k : ℕ}

theorem alignment_pos (d : 2 ≤ k) (h : k ≤ N) : 0 < alignment N k := by
  rw [alignment_eq d h]
  exact div_pos (lt_of_lt_of_le (by positivity) (share_floor (by omega) h))
    (lt_trans (by norm_num) (third d h))

theorem separated (d : 4 ≤ k) (h : k ≤ N) : alignment N k < 1 := by
  rw [alignment_eq (by omega) h]
  exact (div_lt_one (lt_trans (by norm_num) (third (by omega) h))).mpr (share_strict d h)

theorem aligned (d : 2 ≤ k) (h : k ≤ N) :
    alignment N k = 1 ↔ k = 2 ∨ k = 3 := by
  have p : 0 < retained N k := lt_trans (by norm_num) (third d h)
  rw [alignment_eq d h,div_eq_iff p.ne',one_mul,share_eq_iff d h]

theorem same_ray [NeZero N] (d : 2 ≤ k) (h : k ≤ N) :
    (∃ z : ℂ, z ≠ 0 ∧ Slater.single N k = z • boundary N k h) ↔ k = 2 ∨ k = 3 := by
  have w : alignment N k = overlap N k h := by
    rw [alignment_eq d h,split_overlap d h]
  have p := alignment_pos d h
  have e := aligned d h
  rw [w,overlap] at p e
  have b : boundary N k h ≠ 0 := fun z => by simp [z] at p
  have s : Slater.single N k ≠ 0 := fun z => by simp [z] at p
  have v : ‖boundary N k h‖^2 * ‖Slater.single N k‖^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr b)) (pow_ne_zero _ (norm_ne_zero_iff.mpr s))
  rw [← e,← norm_inner_eq_norm_iff b s,div_eq_iff v,one_mul,← mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm

end
end Theory.Giant.Sea
