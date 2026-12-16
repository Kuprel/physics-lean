import FromAxioms.YukawaIntegral
import FromAxioms.QEDCoulomb

/-!
# The static massive pole in three dimensions

Multiply the Coulomb Gaussian layers by exp(−πa²t²) before Fourier
transformation. The frequency parameter a equals the inverse range
divided by 2π in Mathlib's convention.
-/
namespace FromAxioms.YukawaLayers
noncomputable section
open Set MeasureTheory Real FourierTransform QEDCoulomb
open scoped SchwartzMap


def weight (a t : ℝ) := Real.exp (-(π * a^2) * t^2)
def pole (a : ℝ) (k : Space) := (π * (‖k‖^2 + a^2))⁻¹
def tail (a : ℝ) (x : Space) := Real.exp (-(2*π*a*‖x‖)) * ‖x‖⁻¹

theorem frequency (a : ℝ) (k : Space) (hk : k ≠ 0) :
    (∫ t in Ioi (0 : ℝ), weight a t * momentumLayer t k) = pole a k := by
  have hn : -(π * (‖k‖ ^ 2 + a ^ 2)) < 0 := by
    apply neg_neg_of_pos
    positivity
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun s => Real.exp (-(π * (‖k‖ ^ 2 + a ^ 2)) * s)) (by norm_num : (0 : ℝ) < 2)
  rw [integral_exp_mul_Ioi hn 0] at h
  norm_num at h
  rw [pole, mul_inv_rev, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [weight, momentumLayer, mul_left_comm, ← Real.exp_add]
  ring_nf

theorem position {a : ℝ} (ha : 0 ≤ a) (x : Space) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), weight a t * positionLayer t x) = tail a x := by
  let f (s : ℝ) := weight a s⁻¹ * weight ‖x‖ s
  have hr := YukawaIntegral.radial (norm_pos_iff.mpr hx) ha
  change 2 * (∫ t in Ioi (0 : ℝ), f t) = tail a x at hr
  rw [← hr, ← YukawaIntegral.inversion f, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [f, inv_inv, weight, positionLayer]
  ring

theorem compare_pole (a : ℝ) (φ : 𝓢(Space, ℂ)) :
    Integrable (fun k => pole a k * ‖φ k‖) := by
  have hi := (inverse_power_integrable φ 2 (by decide)).const_mul π⁻¹
  refine hi.mono' (by unfold pole; fun_prop) ?_
  have h0 : ∀ᵐ k : Space, k ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with k hk
  unfold pole
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_inv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) pi_pos.le)

theorem compare_tail {a : ℝ} (ha : 0 ≤ a) (φ : 𝓢(Space, ℂ)) :
    Integrable (fun x => tail a x * ‖φ x‖) := by
  refine (inverse_power_integrable φ 1 (by decide)).mono' (by unfold tail; fun_prop) ?_
  filter_upwards with x
  unfold tail
  rw [Real.norm_of_nonneg (by positivity), pow_one, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

theorem transform {a : ℝ} (ha : 0 ≤ a) (φ : 𝓢(Space, ℂ)) :
    (∫ k, pole a k • (𝓕 φ) k) = ∫ x, tail a x • φ x := by
  rw [pair_layers (𝓕 φ) _ (fun t k => weight a t * momentumLayer t k)
      (by unfold Function.uncurry weight momentumLayer; fun_prop)
      (by intro t ht k; unfold weight momentumLayer; positivity) (frequency a)
      (by intro k hk; unfold pole; positivity) (compare_pole a _),
    pair_layers φ _ (fun t x => weight a t * positionLayer t x)
      (by unfold Function.uncurry weight positionLayer; fun_prop)
      (by intro t ht x; unfold weight positionLayer; positivity) (position ha)
      (by intro x hx; unfold tail; positivity) (compare_tail ha _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [mul_smul, integral_smul, fourier_layer φ t ht]

end
end FromAxioms.YukawaLayers
