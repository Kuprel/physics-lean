import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

import FromAxioms.Holography

-- Use the installed proofs for the earlier steps of this draft.
namespace FromAxioms.Holography.Draft

open Set MeasureTheory Filter Topology Real Matrix

/-! ## The surface for an interval -/

/-- The regulated length of the arc over an interval of width `ℓ`. -/
noncomputable def surfaceLength (L ℓ ε : ℝ) : ℝ :=
  hypLength L (fun t => -(ℓ / 2 * Real.sin t)) (fun t => ℓ / 2 * Real.cos t)
    (fun t => ℓ / 2 * Real.sin t) (Real.arcsin (2 * ε / ℓ)) (π - Real.arcsin (2 * ε / ℓ))

/-- Facts about the cutoff angle. -/
theorem cutoff_angle (ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    0 < Real.arcsin (2 * ε / ℓ) ∧ Real.arcsin (2 * ε / ℓ) < π / 2 ∧
      Real.sin (Real.arcsin (2 * ε / ℓ)) = 2 * ε / ℓ ∧
      ℓ / 2 * Real.cos (Real.arcsin (2 * ε / ℓ)) = Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hq0 : 0 < 2 * ε / ℓ := by positivity
  have hq1 : 2 * ε / ℓ < 1 := (div_lt_one hℓ0).mpr hℓ
  refine ⟨Real.arcsin_pos.mpr hq0, Real.arcsin_lt_pi_div_two.mpr hq1,
    Real.sin_arcsin (by linarith) hq1.le, ?_⟩
  rw [Real.cos_arcsin]
  have h1 : ℓ / 2 = Real.sqrt ((ℓ / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
  rw [h1, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- The arc ends at height `ε` on both sides. -/
theorem surface_endpoints (ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    ℓ / 2 * Real.cos (Real.arcsin (2 * ε / ℓ)) = Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) ∧
      ℓ / 2 * Real.sin (Real.arcsin (2 * ε / ℓ)) = ε ∧
      ℓ / 2 * Real.cos (π - Real.arcsin (2 * ε / ℓ)) = -Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) ∧
      ℓ / 2 * Real.sin (π - Real.arcsin (2 * ε / ℓ)) = ε := by
  obtain ⟨-, -, hs, hc⟩ := cutoff_angle ℓ ε hε hℓ
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hz : ℓ / 2 * (2 * ε / ℓ) = ε := by
    field_simp
  refine ⟨hc, by rw [hs, hz], ?_, by rw [Real.sin_pi_sub, hs, hz]⟩
  rw [Real.cos_pi_sub, mul_neg, hc]

/-- The length of the regulated arc in closed form. -/
theorem surfaceLength_eq (L ℓ ε : ℝ) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    surfaceLength L ℓ ε
      = 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε)) := by
  obtain ⟨ht0, ht1, hs, hc⟩ := cutoff_angle ℓ ε hε hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hR : 0 < ℓ / 2 := by positivity
  set t₀ := Real.arcsin (2 * ε / ℓ) with ht₀
  have hs0 : 0 < Real.sin t₀ := by rw [hs]; positivity
  have hc0 : 0 < Real.cos t₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hc1 : Real.cos t₀ < 1 := by
    have h := Real.sin_sq_add_cos_sq t₀
    nlinarith
  unfold surfaceLength
  rw [arc_length_eq L (ℓ / 2) t₀ (π - t₀) hR ht0 (by linarith) (by linarith),
    calib_arc _ _ hR, calib_arc _ _ hR, Real.sin_pi_sub, Real.cos_pi_sub,
    ← sub_eq_add_neg, log_ratio _ _ hs0 (by linarith) (by linarith)
      (Real.sin_sq_add_cos_sq t₀)]
  have hsq : Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) = 2 * Real.sqrt (ℓ ^ 2 / 4 - ε ^ 2) := by
    have h4 : ℓ ^ 2 - 4 * ε ^ 2 = 2 ^ 2 * (ℓ ^ 2 / 4 - ε ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have harg : (1 + Real.cos t₀) / Real.sin t₀
      = (ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε) := by
    rw [hsq, ← hc, hs]
    field_simp
  rw [harg]
  ring

/-- Removing the cutoff. -/
theorem surfaceLength_limit (L ℓ : ℝ) (hℓ : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε - 2 * L * Real.log (ℓ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt
      (fun ε : ℝ => 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ))) 0 := by
    have hg : ContinuousAt (fun ε : ℝ => (ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ)) 0 := by
      fun_prop
    have hg0 : (ℓ + Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2)) / (2 * ℓ) ≠ 0 := by
      have : 0 ≤ Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2) := Real.sqrt_nonneg _
      positivity
    exact continuousAt_const.mul (hg.log hg0)
  have h0 : 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * (0 : ℝ) ^ 2)) / (2 * ℓ)) = 0 := by
    have h1 : ℓ ^ 2 - 4 * (0 : ℝ) ^ 2 = ℓ ^ 2 := by ring
    rw [h1, Real.sqrt_sq hℓ.le]
    have h2 : (ℓ + ℓ) / (2 * ℓ) = 1 := by field_simp; ring
    rw [h2, Real.log_one, mul_zero]
  have htend : Tendsto
      (fun ε : ℝ => 2 * L * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ℓ)))
      (𝓝[>] 0) (𝓝 0) := by
    have := hcont.tendsto
    rw [h0] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine htend.congr' ?_
  have hmem : Ioo (0 : ℝ) (ℓ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hsqrt : 0 ≤ Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2) := Real.sqrt_nonneg _
  rw [surfaceLength_eq L ℓ ε hε0 (by linarith), ← mul_sub,
    ← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp

/-! ## Entropy -/

/-- The central charge of Brown and Henneaux. -/
noncomputable def brownHenneaux (L G : ℝ) : ℝ := 3 * L / (2 * G)

theorem interval_entropy (L G ℓ ε : ℝ) (hG : G ≠ 0) (hε : 0 < ε) (hℓ : 2 * ε < ℓ) :
    surfaceLength L ℓ ε / (4 * G)
      = brownHenneaux L G / 3
        * Real.log ((ℓ + Real.sqrt (ℓ ^ 2 - 4 * ε ^ 2)) / (2 * ε)) := by
  rw [surfaceLength_eq L ℓ ε hε hℓ]
  unfold brownHenneaux
  field_simp
  ring

theorem interval_entropy_limit (L G ℓ : ℝ) (hG : G ≠ 0) (hℓ : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε / (4 * G)
        - brownHenneaux L G / 3 * Real.log (ℓ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h := (surfaceLength_limit L ℓ hℓ).div_const (4 * G)
  rw [zero_div] at h
  refine h.congr fun ε => ?_
  unfold brownHenneaux
  field_simp
  ring

theorem strong_subadditivity (κ ε a b c d : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hab : a < b)
    (hbc : b < c) (hcd : c < d) :
    κ * Real.log ((c - b) / ε) + κ * Real.log ((d - a) / ε)
      ≤ κ * Real.log ((c - a) / ε) + κ * Real.log ((d - b) / ε) := by
  have h1 : 0 < (c - b) / ε := div_pos (by linarith) hε
  have h2 : 0 < (d - a) / ε := div_pos (by linarith) hε
  have h3 : 0 < (c - a) / ε := div_pos (by linarith) hε
  have h4 : 0 < (d - b) / ε := div_pos (by linarith) hε
  rw [← mul_add, ← mul_add, ← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne']
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos h1 h2) ?_) hκ
  rw [div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]

theorem btz_entropy_eq_cardy (L G M : ℝ) (hL : 0 < L) (hG : 0 < G) :
    2 * π * (L * Real.sqrt (8 * G * M)) / (4 * G)
      = 2 * (2 * π * Real.sqrt (brownHenneaux L G * (M * L / 2) / 6)) := by
  have h1 : (8 : ℝ) * G * M = (8 * G) ^ 2 * (M / (8 * G)) := by
    field_simp
  have h2 : brownHenneaux L G * (M * L / 2) / 6 = L ^ 2 * (M / (8 * G)) := by
    unfold brownHenneaux
    field_simp
    ring
  rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  field_simp
  ring

end FromAxioms.Holography.Draft
