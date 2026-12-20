import math.DropletCellSeries

/-!
# Translation on a finite ladder

Multiplication of the ordinary generating series by exp(tX)
accounts for the independent displacement oscillator. At fixed
charge this is a finite sum. The reverse map replaces t by -t.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (u : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk u

def shift (t : ℝ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ r ∈ range (k+1), t^r / r.factorial * u (k-r)

def raw (N k : ℕ) : ℝ := if k ≤ N then ↑(N-k).factorial else 0

def weight (N : ℕ) := shift (-(N:ℝ)⁻¹) (raw N)

theorem series_shift (t : ℝ) (u : ℕ → ℝ) :
    series (shift t u) = rescale t (exp ℝ) * series u := by
  ext k
  rw [series,series,coeff_mk,shift,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r _
  rw [coeff_rescale,coeff_exp,coeff_mk]
  simp [div_eq_mul_inv,mul_comm]

theorem compose (s t : ℝ) (u : ℕ → ℝ) : shift s (shift t u) = shift (s+t) u := by
  have d : series (shift s (shift t u)) = series (shift (s+t) u) := by
    rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]
  funext k
  simpa only [series,coeff_mk] using congrArg (coeff k) d

theorem recover {s : ℝ} {u v : ℕ → ℝ} : shift s v = u ↔ v = shift (-s) u := by
  have e (w : ℕ → ℝ) : shift 0 w = w := by
    funext k
    rw [shift,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    intro r _ p
    simp [zero_pow p]
  constructor
  · rintro rfl
    rw [compose,neg_add_cancel,e]
  rintro rfl
  rw [compose,add_neg_cancel,e]

theorem local_recover {s : ℝ} {u v : ℕ → ℝ} {N : ℕ} :
    (∀ k ≤ N, shift s v k = u k) ↔ ∀ k ≤ N, v k = shift (-s) u k := by
  have cong (t : ℝ) (f g : ℕ → ℝ) (e : ∀ k ≤ N, f k = g k) (k : ℕ) (h : k ≤ N) :
      shift t f k = shift t g k := by
    apply sum_congr rfl
    intro r _
    rw [e (k-r) (by omega)]
  constructor
  · intro h k d
    rw [← cong (-s) _ _ h k d,← recover.mp (rfl : shift s v = shift s v)]
  intro h k d
  rw [cong s _ _ h k d,recover.mpr (rfl : shift (-s) u = shift (-s) u)]

end
end Theory.Droplet.Vacancy
