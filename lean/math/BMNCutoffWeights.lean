import math.BMNCutoffScaling
import math.BMNCutoffAsymptotics
import Mathlib.Analysis.PSeries

/-!
# Convergence of all three weighted mode sums at a moving energy
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Modes Filter Topology Real Finset
variable {g : ℝ} {n : ℕ}
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {e : ι → ℝ}

theorem light_scaled (hg : 0 < g) :
    Tendsto (fun m : ℕ => (m:ℝ)*light g m) atTop (𝓝 ((√g * √2)⁻¹)) := by
  apply (((frequency_slope hg.le).mul_const (√2)).inv₀ (by positivity)).congr'
  filter_upwards [size_eventually] with m hm
  simp only [light,hm,div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
  ring

theorem light_sum (hg : 0 < g) (n : ℕ) :
    Summable (term g n (bulkEnergy g n) (light g) (light g)) := by
  have b : Tendsto (fun m => bulkEnergy g m - bulkEnergy g n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((frequency_grows hg).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)) |>.congr' (Eventually.of_forall fun _ => sub_eq_add_neg _ _ |>.symm)
  have r := ((light_scaled hg).pow 2).div_atTop b
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop n,r.norm.eventually
    (gt_mem_nhds (by rw [norm_zero]; norm_num : ‖(0:ℝ)‖ < 1))] with m hm ha
  have p : 0 < m := by omega
  rw [le_div_iff₀ (by positivity),term,ite_eq_right hm.ne',← Real.norm_of_nonneg
    (sq_nonneg (m:ℝ)),← norm_mul]
  apply le_of_eq_of_le _ ha.le
  congr 1
  ring

theorem primary (hg : 0 < g) (hM : Tendsto M F atTop)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => total (M i) g n (e i) (light g) (light g)) F
      (𝓝 (∑' m, term g n (bulkEnergy g n) (light g) (light g) m)) := by
  have h := light_sum hg n
  have a := h.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have b := h.abs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [div_one] using transport hg hM he (q := fun _ => 1)
    (f := light g) (k := light g) (fun _ => zero_lt_one)
    (a := ∑' m, term g n (bulkEnergy g n) (light g) (light g) m)
    (b := ∑' m, |term g n (bulkEnergy g n) (light g) (light g) m|)
    (by simpa only [Function.comp_def,div_one,total] using a)
    (by simpa only [Function.comp_def,div_one,absolute] using b)

theorem ratio (hg : 0 < g) (n : ℕ) :
    Tendsto (fun m => heavy g m/(bulkEnergy g m-bulkEnergy g n)) atTop (𝓝 (√2/2)) := by
  have a := (heavy_slope hg).div (denominator_rate hg n) (by positivity)
  rw [show √2*√g/(2*√g) = √2/2 by field_simp] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply]
  field_simp

theorem mixed (hg : 0 < g) (hM : Tendsto M F atTop)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => total (M i) g n (e i) (light g) (heavy g)/count (M i))
      F (𝓝 0) := by
  have a : Tendsto (term g n (bulkEnergy g n) (light g) (heavy g)) atTop (𝓝 0) := by
    have b := (light_limit hg).mul (ratio hg n)
    rw [zero_mul] at b
    apply b.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    simp only [term,ite_eq_right hm.ne',mul_div_assoc]
  exact transport hg hM he count_pos (cesaro a) (cesaro a.abs)

theorem dominant (hg : 0 < g) (hM : Tendsto M F atTop)
    (he : Tendsto e F (𝓝 (bulkEnergy g n))) :
    Tendsto (fun i => total (M i) g n (e i) (heavy g) (heavy g)/count (M i)^2)
      F (𝓝 (√g/2)) := by
  let f := term g n (bulkEnergy g n) (heavy g) (heavy g)
  have a : Tendsto (fun m : ℕ => f m/m) atTop (𝓝 (√g)) := by
    have b := (heavy_slope hg).mul (ratio hg n)
    rw [show √2*√g*(√2/2) = √g by
      rw [← mul_div_assoc,mul_right_comm,← sq,sq_sqrt (by norm_num)]; ring] at b
    apply b.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    simp only [f,term,ite_eq_right hm.ne']
    ring
  have b : Tendsto (fun m : ℕ => |f m|/m) atTop (𝓝 |√g|) := by
    simpa only [abs_div,Nat.abs_cast] using a.abs
  exact transport hg hM he (q := fun m => count m^2) (fun m => pow_pos (count_pos m) 2)
    (quadratic_sum a) (quadratic_sum b)

end
end Theory.PlaneWave.Cutoff
