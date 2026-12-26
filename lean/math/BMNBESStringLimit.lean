import math.BMNBESSeries
import math.BMNBetheCharges

/-!
# A uniform error estimate for the summed phase in the string limit
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def mass (b : ℝ) := ∑' p, major b p
def leading (p : Pair) := adjacent (lower p) p.2

variable {b h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem leading_le (p : Pair) : |leading p| ≤ 1 := by
  unfold leading adjacent
  split
  · have t : 1 ≤ (lower p:ℝ) := by exact_mod_cast lower_pos p
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le t (by linarith))
  simp

theorem leading_sum (x : ℝ) (hw : 0 < w) :
    (∑' p, profile x w p * leading p) = Bethe.series x w := by
  rw [(pair_sum x hw leading_le).tsum_prod,Bethe.series]
  refine tsum_congr fun m => ?_
  rw [tsum_eq_single 0 (fun l a => by simp [leading,adjacent,a])]
  simp only [profile,leading,adjacent,ite_true,upper,lower,oddIndex,Nat.cast_add,
    Nat.cast_one,mul_zero,zero_add,pow_zero,mul_one,Bethe.term]
  rw [show (m:ℝ)+1+1=m+2 by ring]
  field_simp

theorem pair_total {d : Pair → ℝ} {c : ℝ} (hb : |Bethe.ratio w| ≤ b) (ht : b < 1)
    (h : ∀ p, |d p| ≤ c) :
    |∑' p, profile x w p * d p| ≤ mass b * c := by
  have s := (major_sum ((abs_nonneg _).trans hb) ht).mul_right c
  have e (p : Pair) : ‖profile x w p * d p‖ ≤ major b p * c := pair_bound hb (h p) p
  have q := (Summable.of_norm_bounded s e).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm q).trans ((q.tsum_le_tsum e s).trans_eq tsum_mul_right)

theorem divided_err (hh : 0 < h) (p : Pair) : |divided h p-leading p| ≤ 4*π/h := by
  rw [divided,leading,div_sub' hh.ne',abs_div,abs_of_pos hh]
  exact div_le_div_of_nonneg_right (adjacent_bound (lower_pos p) p.2 hh) hh.le

end
end Theory.PlaneWave.BES
