import math.DropletVacancyCancel
import math.D3VacancyWords

/-!
# Cancellation between matrix insertions with the same endpoints

Each factor uses the norm of its separate vacuum excitation. The
quartic and double quadratic readings then have opposite signs and
an exact relative power which depends on the rank alone.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open MatrixOscillator Droplet Filter Topology

variable {N k : ℕ}

theorem split_pair (h : k ≤ N) (d : 4 ≤ k) :
    Minor.reading N k [2,2] = -(Vacancy.relative N : ℂ) * Minor.reading N k [4] := by
  have n : 0 < N := by omega
  rw [sequence_exact n h (show [2,2].sum ≤ k from d) (by simp),
    sequence_exact n h (show [4].sum ≤ k from d) (by simp),Vacancy.split h d]

def combined (N k : ℕ) :=
  ‖Minor.reading N k [4] + Minor.reading N k [2,2]‖^2 / ‖Minor.reading N k [4]‖^2

theorem direct_ne (h : k ≤ N) (d : 4 ≤ k) (v : k-4 ≠ 1) :
    ‖Minor.reading N k [4]‖^2 ≠ 0 := by
  rw [single_exact (by omega) h]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (mt (extinguished h d (by decide)).mp v))

theorem double_ratio (h : k ≤ N) (d : 4 ≤ k) (v : k-4 ≠ 1) :
    ‖Minor.reading N k [2,2]‖^2 / ‖Minor.reading N k [4]‖^2 = Vacancy.quotient N := by
  rw [split_pair h d,norm_mul,mul_pow,mul_div_cancel_right₀ _ (direct_ne h d v),
    norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,Vacancy.relative_sq (d.trans h)]

theorem combined_eq (h : k ≤ N) (d : 4 ≤ k) (v : k-4 ≠ 1) :
    combined N k = (1-Vacancy.relative N)^2 := by
  rw [combined,split_pair h d,neg_mul,← sub_eq_add_neg,← one_sub_mul,norm_mul,mul_pow,
    mul_div_cancel_right₀ _ (direct_ne h d v),← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem combined_range (h : k ≤ N) (d : 4 ≤ k) (v : k-4 ≠ 1) :
    combined N k ∈ Set.Ioo (0:ℝ) 1 := by
  rw [combined_eq h d v]
  have a := Vacancy.relative_pos (d.trans h)
  have b := Vacancy.relative_lt (d.trans h)
  exact ⟨sq_pos_of_pos (sub_pos.mpr b),by nlinarith⟩

theorem combined_limit {K : ℕ → ℕ} (h : ∀ᶠ N in atTop, 4 ≤ K N ∧ K N ≤ N ∧ K N-4 ≠ 1) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * combined N (K N)) atTop (𝓝 4) := by
  apply Vacancy.cancel_limit.congr'
  filter_upwards [h] with N b
  rw [combined_eq b.2.1 b.1 b.2.2]

end
end Theory.Giant.Sea.FiniteRank
