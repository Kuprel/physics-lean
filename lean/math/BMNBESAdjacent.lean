import math.BMNBESLogMoment
import math.BMNBESMoments
import math.BMNBESStrong

/-!
# Only adjacent charges contribute at leading order in the strong limit
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology Real
variable {j l : ℕ} {h : ℝ}

def adjacent (j l : ℕ) := if l = 0 then 1/((j:ℝ)*(j+1)) else 0

theorem separated_log (j l : ℕ) (p : ℝ × ℝ) :
    harmonicS (j+l) p.1*harmonicS l p.2*(gap p * log (gap p)) =
      4*(pairedLog (j+l) p.1*sinPair l p.2) +
      4*(sinPair (j+l) p.1*pairedLog l p.2) +
      (4*log 4)*(sinPair (j+l) p.1*sinPair l p.2) := by
  unfold gap pairedLog sinPair
  by_cases a : sin p.1 = 0
  · simp [a]
  by_cases b : sin p.2 = 0
  · simp [b]
  rw [log_mul (mul_ne_zero (by norm_num) a) b, log_mul (by norm_num) a]
  ring

theorem logarithmic (hj : 0 < j) (l : ℕ) :
    -2*moment j l (fun z => z * log z) = adjacent j l := by
  have a := (pairedLog_cont (j+l)).comp (continuous_fst (Y := ℝ))
  have b := (sinPair_cont l).comp (continuous_snd (X := ℝ))
  have c := (sinPair_cont (j+l)).comp (continuous_fst (Y := ℝ))
  have d := (pairedLog_cont l).comp (continuous_snd (X := ℝ))
  simp only [Function.comp_def] at a b c d
  have f : Continuous (fun p : ℝ × ℝ => 4*(pairedLog (j+l) p.1*sinPair l p.2)) :=
    continuous_const.mul (a.mul b)
  have g : Continuous (fun p : ℝ × ℝ => 4*(sinPair (j+l) p.1*pairedLog l p.2)) :=
    continuous_const.mul (c.mul d)
  have u : Continuous (fun p : ℝ × ℝ => (4*log 4)*(sinPair (j+l) p.1*sinPair l p.2)) :=
    continuous_const.mul (c.mul b)
  simp only [moment,separated_log]
  erw [square_add π (f.add g) u,square_add π f g]
  simp only [square_mul,square_product,sinPair_mean,ite_eq_right (by omega : j+l ≠ 0),
    zero_mul,mul_zero,add_zero,log_mean (by omega : 0 < j+l),adjacent]
  by_cases e : l = 0
  · subst l
    simp
    field_simp
  simp [e]

theorem adjacent_bound (hj : 0 < j) (l : ℕ) (hh : 0 < h) :
    |coeff h j l-h*adjacent j l| ≤ 4*π := by
  let f (z : ℝ) := argument (h*z)
  let g (z : ℝ) := argument h*z
  let k (z : ℝ) := (2*h)*(z*log z)
  have a : Continuous f := argument_cont.comp (continuous_const.mul continuous_id)
  have b : Continuous g := continuous_const.mul continuous_id
  have c : Continuous k := continuous_const.mul continuous_mul_log
  have e : coeff h j l-h*adjacent j l = moment j l (fun z => f z - g z + k z) := by
    erw [moment_add j l (a.sub b) c,moment_sub j l a b]
    unfold g k
    rw [moment_mul _ _ _ (fun z => z),moment_linear hj,moment_mul _ _ _ (fun z => z*log z),
      ← logarithmic hj]
    change moment j l f - _ = _
    ring
  rw [e]
  apply moment_bound
  intro z hz
  unfold f g k
  rw [mul_comm (argument h),← mul_assoc (2*h)]
  exact strong_bound hh hz.1 hz.2

theorem adjacent_limit (hj : 0 < j) (l : ℕ) :
    Tendsto (fun h => coeff h j l/h) atTop (𝓝 (adjacent j l)) := by
  have t : Tendsto (fun h : ℝ => 4*π/h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [Real.norm_eq_abs,div_sub' hh.ne',abs_div,abs_of_pos hh]
  exact div_le_div_of_nonneg_right (adjacent_bound hj l hh) hh.le

end
end Theory.PlaneWave.BES
