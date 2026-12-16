import FromAxioms.Holography

/-!
# Thermal intervals on the line

The CFT input is the normalized two-point law for replica twist fields
of total scaling dimension c(n - 1/n)/12. The exponential cylinder map
acts on both insertion points and on the cutoff at each endpoint.
-/
namespace FromAxioms.ThermalInterval
open Real Set Filter Topology Holography
noncomputable section

def span (β ℓ : ℝ) := β / π * sinh (π * ℓ / β)
def entropy (c β ℓ ε : ℝ) := c/3 * log (β / (π*ε) * sinh (π*ℓ/β))
def logMoment (c β ℓ ε n : ℝ) := -(c/6) * (n - 1/n) * log (span β ℓ / ε)

theorem cylinder (β ℓ : ℝ) :
    (exp (π*ℓ/β) - exp (-(π*ℓ/β))) / (2*π/β) = span β ℓ := by
  rw [span, Real.sinh_eq]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem form (c β ℓ ε : ℝ) :
    entropy c β ℓ ε = c/3 * log (span β ℓ / ε) := by
  rw [entropy, span]
  congr 2
  ring

theorem replica (c β ℓ ε : ℝ) :
    Tendsto (fun n => logMoment c β ℓ ε n / (1-n)) (𝓝[≠] 1) (𝓝 (entropy c β ℓ ε)) := by
  have h : HasDerivAt (logMoment c β ℓ ε) (-entropy c β ℓ ε) 1 := by
    have hd := hasDerivAt_id' (1:ℝ)
    have he := ((hd.sub (hd.inv one_ne_zero)).const_mul (-(c/6))).mul_const (log (span β ℓ / ε))
    unfold logMoment
    simp only [one_div, form]
    convert! he using 1
    ring
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).neg
  rw [neg_neg] at ht
  refine ht.congr fun n => ?_
  rw [slope_def_field,show logMoment c β ℓ ε 1 = 0 by simp [logMoment],sub_zero,
    ← div_neg,neg_sub]

theorem vacuum (c : ℝ) {ℓ ε : ℝ} (hl : 0 < ℓ) (he : 0 < ε) :
    Tendsto (fun β => entropy c β ℓ ε) atTop (𝓝 (c/3 * log (ℓ/ε))) := by
  have ht : Tendsto (fun β : ℝ => π*ℓ/β) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact ne_of_gt (by positivity : 0 < π*ℓ/β)
  have hs : Tendsto (span · ℓ) atTop (𝓝 ℓ) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)).comp ht
    have hh := h.const_mul ℓ
    rw [cosh_zero, mul_one] at hh
    refine hh.congr fun β => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero, sinh_zero, span]
    have hp := pi_pos
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp
  have h := ((hs.div_const ε).log (div_pos hl he).ne').const_mul (c/3)
  exact h.congr fun β => (form c β ℓ ε).symm

/-- At zero temperature the UV error goes to zero in the same scheme. -/
theorem ads (L G ℓ : ℝ) (hg : G ≠ 0) (hl : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε / (4*G) - brownHenneaux L G / 3 * log (ℓ/ε))
      (𝓝[>] 0) (𝓝 0) := interval_entropy_limit L G ℓ hg hl

end
end FromAxioms.ThermalInterval
