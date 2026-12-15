import FromAxioms.ThermalBoundary

/-!
# KMS boundary values of the accelerated massless scalar

Use a single proper time difference s. Smearing both limits against the
same arbitrary test displays the reversal of operator order explicitly.
The equality inside the strip is used before taking the second limit.
-/

namespace FromAxioms.KMSBoundary
noncomputable section
open MeasureTheory Real Filter Topology VacuumModes VacuumTest ThermalImages
  ThermalSpectrum ThermalBoundary
open scoped SchwartzMap

variable {a : ℝ} (ha : 0 < a)

theorem period_pos (ha : 0 < a) : 0 < period a := by unfold period; positivity

def ordered (ha : 0 < a) (D R : Separation ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  contribution D (period_pos ha) le_rfl + contribution R (period_pos ha) (period_pos ha).le

def W (ha : 0 < a) := ordered ha inertial backward
def opposite (ha : 0 < a) := ordered ha backward inertial

def reading (a ε : ℝ) (f : 𝓢(ℝ, ℂ)) :=
  ∫ s : ℝ, accelerated a (shifted s ε) * f s

include ha in
theorem approach (D R : Separation ℝ) (hr : ∀ s, D.r s = 0) (hr' : ∀ s, R.r s = 0)
    (ht : ∀ s, R.t s = -D.t s) (hn : ∀ s, s ≠ 0 → D.t s ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε => ∫ s : ℝ, accelerated a (shifted (D.t s) ε) * f s)
      (𝓝[>] 0) (𝓝 (ordered ha D R f)) := by
  have hp := period_pos ha
  have hsmall := (eventually_lt_nhds hp).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h₁ := pair_limit D f hp (r := id) (δ := 0) nhdsWithin_le_nhds
    (by filter_upwards [self_mem_nhdsWithin] with t ht' using (show 0 < t from ht').le)
  have h₂ := pair_limit R f hp (r := fun t => period a - t) (δ := period a)
    (by simpa using ((tendsto_const_nhds (x := period a)).sub
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)))
    (hsmall.mono fun t ht' => (sub_pos.mpr ht').le)
  rw [ordered, add_apply, contribution_apply, contribution_apply]
  refine (h₁.add h₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε he hb
  have hD := interchange D f hp (show 0 < ε from he) hr
  have hR := interchange R f hp (sub_pos.mpr hb) hr'
  rw [id_eq, ← hD.2, ← hR.2, ← integral_add hD.1 hR.1]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs
  rw [resolve ha he hb (hn s hs), ht, add_mul]

/-- The upper edge gives W(s). The lower edge gives the expectation
with the operators exchanged, with the Planck weights interchanged. -/
theorem kms (ha : 0 < a) (f : 𝓢(ℝ, ℂ)) :
    AnalyticOnNhd ℂ (accelerated a) (strip a) ∧
    Tendsto (fun ε => reading a ε f) (𝓝[>] 0) (𝓝 (W ha f)) ∧
    Tendsto (fun ε => reading a (period a - ε) f) (𝓝[>] 0) (𝓝 (opposite ha f)) := by
  refine ⟨analytic ha, approach ha inertial backward (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => id) f, ?_⟩
  refine (approach ha backward inertial (fun _ => rfl) (fun _ => rfl) (fun s => by
    simp [inertial, backward]) (fun _ hs => neg_ne_zero.mpr hs) f).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (period_pos ha)).filter_mono
    nhdsWithin_le_nhds] with ε he hb
  apply integral_congr_ae
  filter_upwards with s
  exact congrArg (· * f s) (reverse_order ha he hb s).symm

end
end FromAxioms.KMSBoundary
