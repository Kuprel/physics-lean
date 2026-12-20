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
  simp only [profile,leading,adjacent,if_true,upper,lower,oddIndex,Nat.cast_add,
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

theorem string_error (hh : 0 < h) (x : ℝ) (hw : 0 < w)
    (hb : |Bethe.ratio w| ≤ b) (ht : b < 1) :
    |series h x w - Bethe.series x w| ≤ mass b * (4*π/h) := by
  have z := pair_total (x := x) hb ht (d := fun p => divided h p - leading p)
    (divided_err hh)
  simp only [mul_sub] at z
  rw [(pair_sum x hw (divided_bound h)).tsum_sub (pair_sum x hw leading_le),
    leading_sum x hw] at z
  exact z

theorem strong_series (hh : Tendsto H l atTop) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) :
    Tendsto (fun i => series (H i) (X i) (W i)) l (𝓝 (Bethe.series x w)) := by
  obtain ⟨b,hb,ht⟩ := exists_between (Bethe.ratio_bound hp)
  have s : Tendsto (fun i => series (H i) (X i) (W i) - Bethe.series (X i) (W i)) l
      (𝓝 0) := by
    have v : Tendsto (fun i => mass b * (4*π/H i)) l (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 4*π) |>.div_atTop hh).const_mul (mass b)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0),hw.eventually (lt_mem_nhds hp),
      (ratio_limit hw hp).abs.eventually (ge_mem_nhds hb)] with i hi u a
    rw [Real.norm_eq_abs]
    exact string_error hi _ u a ht
  simpa only [sub_add_cancel,zero_add] using s.add (Bethe.series_limit hx hw hp)

theorem strong_extra (hh : Tendsto H l atTop) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => extra (H i) (X i) (W i)) l (𝓝 (Bethe.extra x w)) :=
  (((ratio_limit hw hp).const_mul _).div ((continuous_sinc.tendsto _).comp hx) hs).mul
    (strong_series hh hx hw hp)

end
end Theory.PlaneWave.BES
