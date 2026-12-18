import math.FourierPackets

/-!
# Integrable time decay for the free packets in dimension greater than two

The envelope is uniform in the spatial point and the modulation label.
The constant depends only on the Laplacian coefficient and dimension.
-/
namespace Theory.SchrodingerMath.Packets
open Complex MeasureTheory FourierTransform Filter Theory.SchrodingerMath.Fourier
open scoped InnerProductSpace Real
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def rate (c : ℝ) := c * (2*π)^2

def envelope (c r t : ℝ) : ℝ := (π * (1 + (rate c)⁻¹)) ^ r * (1 + ‖t‖) ^ (-r)

theorem envelope_integrable (c : ℝ) {r : ℝ} (hr : 1 < r) : Integrable (envelope c r) :=
  (integrable_one_add_norm (by simpa using hr :
    (Module.finrank ℝ ℝ : ℝ) < r)).const_mul _

theorem width_lower {c : ℝ} (hc : 0 < c) (t : ℝ) :
    1 + ‖t‖ ≤ (1 + (rate c)⁻¹) * ‖width c t‖ := by
  have hr : 0 < rate c := by unfold rate; positivity
  have ha := Complex.abs_re_le_norm (width c t)
  have hb := Complex.abs_im_le_norm (width c t)
  have re : (width c t).re = 1 := by
    simp only [width,add_re,mul_I_re,ofReal_im,neg_zero,add_zero,one_re]
  have im : (width c t).im = t * rate c := by
    simp only [width,add_im,mul_I_im,ofReal_re,one_im,zero_add,rate]
  rw [re,abs_one] at ha
  rw [im,abs_mul,abs_of_pos hr] at hb
  rw [add_mul,one_mul,Real.norm_eq_abs]
  exact add_le_add ha ((le_inv_mul_iff₀ hr).mpr (by rwa [mul_comm]))

theorem prefactor {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (t : ℝ) :
    ‖((π : ℂ) / width c t) ^ (r : ℂ)‖ ≤ envelope c r t := by
  have hr' : 0 < rate c := by unfold rate; positivity
  have ha := width_lower hc t
  have hpos : 0 < ‖width c t‖ := norm_pos_iff.mpr (by
    intro h
    rw [h,norm_zero,mul_zero] at ha
    linarith [norm_nonneg t])
  have hd : 0 < 1 + ‖t‖ := by positivity
  rw [Complex.norm_cpow_real,norm_div,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    envelope,Real.rpow_neg hd.le,← div_eq_mul_inv,← Real.div_rpow (by positivity) hd.le]
  apply Real.rpow_le_rpow (by positivity) _ hr
  rw [div_le_div_iff₀ hpos hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha Real.pi_pos.le

theorem spatial_factor {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    ‖cexp (-(π : ℂ)^2 * (x:ℂ)^2 / b)‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.div_re,ofReal_im,ofReal_re,
    zero_mul,zero_div,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) hb.le) (normSq_nonneg _)

theorem decay {c : ℝ} (hc : 0 < c) (t : ℝ) (a : X) :
    ∀ᵐ x, ‖(free c).U t (packet a) x‖ ≤ envelope c ((Module.finrank ℝ X : ℝ)/2) t := by
  filter_upwards [free_packet c t a] with x hx
  rw [hx,norm_mul]
  have he := prefactor (r := (Module.finrank ℝ X : ℝ)/2) hc (by positivity) t
  push_cast at he
  exact (mul_le_of_le_one_right (norm_nonneg _) (spatial_factor (width_pos c t) _)).trans he

end
end Theory.SchrodingerMath.Packets
