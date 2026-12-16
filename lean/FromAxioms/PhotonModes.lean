import FromAxioms.ModeLimit
import FromAxioms.ContinuumGas

/-!
# From a periodic photon box to the Planck measure

Use angular-frequency coordinates x = c k. A mesh a corresponds to
box side 2π c/a. The factor two counts the helicities. Boltzmann's
constant is included in the temperature T and h denotes ℏ.
-/
namespace FromAxioms.ModeLattice
open MeasureTheory Real Filter Topology Set
noncomputable section

theorem radial (W : ℝ → ℝ) :
    (∫ x : Space 3, W ‖x‖) = 4*π * ∫ r in Ioi (0:ℝ), r^2 * W r := by
  rw [integral_fun_norm_addHaar volume W]
  simp only [Space, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3),
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat, show 3-1=2 by rfl]
  ring

namespace Photon
variable {h c T : ℝ} {a : ℕ → ℝ}
def packet (h c T r : ℝ) := (2*h/(2*π*c)^3) * (r / (exp (h/T*r)-1))

theorem positive (hh : 0 < h) (hc : 0 < c) (ht : 0 < T) :
    ∀ r, 0 < r → 0 ≤ packet h c T r := by
  intro r hr
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (div_pos hh ht) hr))
  unfold packet
  positivity

theorem antitone (hh : 0 < h) (hc : 0 < c) (ht : 0 < T) :
    AntitoneOn (packet h c T) (Ioi 0) := by
  intro r hr s hs hrs
  have ha := div_pos hh ht
  have hr' := mul_pos ha (mem_Ioi.mp hr)
  have hs' := mul_pos ha (mem_Ioi.mp hs)
  have e := convexOn_exp.secant_mono (mem_univ 0) (mem_univ _) (mem_univ _) hr'.ne'
    hs'.ne' (mul_le_mul_of_nonneg_left hrs ha.le)
  rw [exp_zero,sub_zero,sub_zero,div_le_div_iff₀ hr' hs'] at e
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*h/(2*π*c)^3)
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hs'))
    (sub_pos.mpr (one_lt_exp_iff.mpr hr'))]
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem integrable (hh : 0 < h) (ht : 0 < T) (c : ℝ) :
    Integrable (fun x : Space 3 => packet h c T ‖x‖) := by
  rw [integrable_fun_norm_addHaar]
  have hi := (BoseIntegral.integrable_iff (s:=4) (by norm_num) (div_pos hh ht)).2 (by norm_num)
  have he : (fun r : ℝ => r^2 * packet h c T r) =
      fun r => (2*h/(2*π*c)^3) * BoseIntegral.weight 4 (h/T) r := by
    funext r
    rw [packet,BoseIntegral.weight,show (4:ℝ)-1 = 3 by norm_num,
      show r ^ (3:ℝ) = r ^ (3:ℕ) by exact_mod_cast Real.rpow_natCast r 3]
    ring
  simpa only [Space,finrank_euclideanSpace_fin,show 3-1=2 by rfl,smul_eq_mul,he]
    using (show IntegrableOn (fun r : ℝ => r^2 * packet h c T r) (Ioi 0) by
      rw [he]; exact hi.const_mul _)

theorem continuum (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (hh : 0 < h) (hc : 0 < c) (ht : 0 < T)
    {G : Space 3 → ℝ} (hg : ∀ x, x ≠ 0 → ContinuousAt G x) (bound : ∀ x, ‖G x‖ ≤ 1) :
    Tendsto (fun n => density (a n) (fun x => G x * packet h c T ‖x‖)) atTop
      (𝓝 (∫ x, G x * packet h c T ‖x‖)) := by
  apply limit ha hl _ (integrable hh ht c) (antitone hh hc ht) (positive hh hc ht)
  · intro n
    simp [packet]
  · intro n y hy
    rw [norm_mul,Real.norm_of_nonneg (positive hh hc ht _ (norm_pos_iff.mpr hy))]
    exact mul_le_of_le_one_left (positive hh hc ht _ (norm_pos_iff.mpr hy)) (bound y)
  · intro x hx y hy
    apply (hg x hx |>.tendsto.comp hy).mul
    have he := (one_lt_exp_iff.mpr (mul_pos (div_pos hh ht) (norm_pos_iff.mpr hx))).ne'
    unfold packet
    exact (hy.norm.div ((Real.continuous_exp.continuousAt.tendsto.comp
      (hy.norm.const_mul (h/T))).sub_const 1) (sub_ne_zero.mpr he)).const_mul _

theorem spectrum (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (hh : 0 < h) (hc : 0 < c) (ht : 0 < T)
    {g : ℝ → ℝ} (hg : Continuous g) (bound : ∀ r, ‖g r‖ ≤ 1) :
    Tendsto (fun n => density (a n) (fun x : Space 3 => g ‖x‖ * packet h c T ‖x‖)) atTop
      (𝓝 (∫ r in Ioi 0, g r * ContinuumGas.photon h c T r)) := by
  have he : (∫ x : Space 3, g ‖x‖ * packet h c T ‖x‖) =
      ∫ r in Ioi 0, g r * ContinuumGas.photon h c T r := by
    rw [radial (fun r => g r * packet h c T r), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only
    rw [ContinuumGas.planck,packet,div_mul_eq_mul_div h T r]
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    have hp := pi_pos
    field_simp
    ring
  rw [← he]
  exact continuum ha hl hh hc ht (fun _ _ => (hg.comp continuous_norm).continuousAt)
    (fun _ => bound _)

theorem total (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (hh : 0 < h) (hc : 0 < c) (ht : 0 < T) :
    Tendsto (fun n => density (a n) (fun x : Space 3 => packet h c T ‖x‖)) atTop
      (𝓝 (π^2*T^4/(15*h^3*c^3))) := by
  simpa only [one_mul,ContinuumGas.density hh ht] using
    spectrum ha hl hh hc ht (g:=fun _ => 1) continuous_const (by simp)
end Photon
end
end FromAxioms.ModeLattice
