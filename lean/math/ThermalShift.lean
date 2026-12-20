import math.ThermalIsing

/-!
# Thermal symmetry fixes both vacuum shifts

Start with the mode spacings and arbitrary additive shifts.
The exchange rules for the three chiral traces at even one
non-self-dual temperature select −1/48 and 1/24 uniquely.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Real ModularSpectrum

variable {b : ℝ}

theorem trace_shift (b a s e v : ℝ) :
    trace b a s e = exp (-b*(e-v)) * trace b a s v := by
  rw [trace,trace,← mul_assoc,← exp_add]
  ring_nf

theorem ns_positive (hb : 0 < b) : 0 < ns b := by
  have h := ns_formula hb
  exact pos_of_mul_pos_left (h.symm ▸ sq_pos_of_pos (positive hb))
    (mul_pos (positive (by positivity)) (positive (by positivity))).le

theorem periodic_positive (hb : 0 < b) : 0 < periodic b := by
  have h := periodic_formula hb
  exact pos_of_mul_pos_left (h.symm ▸ positive (by positivity : 0 < 2*b)) (positive hb).le

theorem shifts (hb : 0 < b) (ne : b ≠ dual b) (e v : ℝ) :
    (trace b (1/2) 1 e = trace (dual b) (1/2) 1 e ∧
     trace b (1/2) (-1) e = √2 * trace (dual b) 1 1 v) ↔
    e = -1/48 ∧ v = 1/24 := by
  constructor
  · rintro ⟨h,g⟩
    rw [trace_shift _ _ _ _ (-1/48),trace_shift (dual b) _ _ _ (-1/48),
      ← ns,← ns,exchange_ns hb] at h
    replace h := exp_injective (mul_right_cancel₀ (ns_positive hb).ne' h)
    have a := mul_left_cancel₀ (show -b + dual b ≠ 0 by exact fun he => ne (by linarith))
      (show (-b + dual b)*(e - -1/48) = (-b + dual b) * 0 by linarith)
    have r : e = -1/48 := sub_eq_zero.mp a
    rw [r,← twisted,← exchange_periodic hb,trace_shift (dual b) 1 1 v (1/24),
      ← periodic] at g
    replace g := mul_left_cancel₀ (by positivity : √2 ≠ 0) g
    have u := periodic_positive (dual_pos hb)
    have f : exp 0 * periodic (dual b) = exp (-(dual b)*(v-1/24)) * periodic (dual b) := by
      rwa [exp_zero,one_mul]
    replace f := exp_injective (mul_right_cancel₀ u.ne' f)
    rw [eq_comm,mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr (dual_pos hb).ne'),sub_eq_zero] at f
    exact ⟨r,f⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨(exchange_ns hb).symm,(exchange_periodic hb).symm⟩

end
end Theory.ThermalCircle
