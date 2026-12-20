import math.D3DetectorGain
import math.OrbitalConcentration

/-!
# The gain at fixed height in the droplet chart

This estimate is uniform in the incoming charge. It uses the exact
finite-rank radius of the selected orbital before taking a limit.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

def height (N : ℕ) (Y : ℝ) := Real.sqrt N * Y

def fraction (s Y : ℝ) := Y^2 / (s + Y^2)

def gainError (r : ℕ) (Y : ℝ) :=
  ReciprocalPower.coefficient r / (4 * Y^2) + 2*r

variable {N k q r : ℕ} {Y : ℝ}

theorem height_pos (hn : 0 < N) (hy : 0 < Y) : 0 < height N Y :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) hy

theorem height_sq (N : ℕ) (Y : ℝ) : height N Y ^ 2 = N * Y^2 := by
  rw [height,mul_pow,Real.sq_sqrt (by positivity)]

theorem mean_formula (m r : ℕ) (hn : 0 < N) (Y : ℝ) :
    Husimi.atMean m r (height N Y) = fraction (Husimi.radiusMean m / N) Y ^ r := by
  have a : (N:ℝ) ≠ 0 := by positivity
  rw [Husimi.atMean,height_sq,fraction]
  congr 1
  field_simp

theorem spread_bound (m r : ℕ) (hn : 0 < N) (hy : 0 < Y) :
    Husimi.width m r (height N Y) * Husimi.radiusMean m ≤
      ReciprocalPower.coefficient r / (4 * Y^2) / N := by
  have p := Husimi.radiusMean_pos m
  have c := ReciprocalPower.coefficient_nonneg r
  rw [Husimi.width,height_sq]
  field_simp
  have v := mul_nonneg c (sq_nonneg (Husimi.radiusMean m - (N:ℝ)*Y^2))
  linarith

theorem gain_bound (v : q ≤ r) (hn : 0 < N) (hy : 0 < Y) (k : ℕ) :
    |gain N k q r (height N Y) - fraction (Husimi.radiusMean (N-k+q) / N) Y ^ r| ≤
      gainError r Y / N := by
  have a := height_pos hn hy
  obtain ⟨b,c⟩ := Husimi.concentration (N-k+q) r a
  rw [← mean_formula _ _ hn,gain,add_sub_right_comm,gainError,add_div]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg b,abs_div,Nat.abs_cast]
  exact add_le_add (c.trans (spread_bound _ _ hn hy))
    (div_le_div_of_nonneg_right (correction_bound v a N k) (by positivity))

theorem mean_limit {K : ℕ → ℕ} {a : ℝ} (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => Husimi.radiusMean (N-K N+q) / N) atTop (𝓝 (1-a)) := by
  have s : Tendsto (fun N : ℕ => ((q:ℝ)+1)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := ((tendsto_const_nhds (x := (1:ℝ))).sub e).add s
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [h,eventually_gt_atTop 0] with N hN p
  rw [Husimi.radiusMean,Nat.cast_add,Nat.cast_sub hN]
  field_simp
  ring

theorem gain_limit {K : ℕ → ℕ} {a : ℝ} (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (b : a ≤ 1)
    (v : q ≤ r) (hy : 0 < Y) :
    Tendsto (fun N => gain N (K N) q r (height N Y)) atTop (𝓝 (fraction (1-a) Y ^ r)) := by
  have p : (1-a) + Y^2 ≠ 0 := (add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (by positivity)).ne'
  have t := ((tendsto_const_nhds (x := Y^2)).div
    ((mean_limit h e q).add_const (Y^2)) p).pow r
  have z : Tendsto (fun N : ℕ => gainError r Y / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have w : Tendsto (fun N => gain N (K N) q r (height N Y) -
      fraction (Husimi.radiusMean (N-K N+q) / N) Y ^ r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      ((eventually_gt_atTop 0).mono fun N hn => gain_bound v hn hy (K N)) z
  simpa only [fraction,Pi.div_apply,sub_add_cancel,zero_add] using w.add t

end
end Theory.Giant.Sea
