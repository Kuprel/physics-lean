import FromAxioms.ComptonEnergy

/-!
# Two-body phase space per outgoing solid angle

Spatial momentum conservation fixes the recoil. The photon radial
density v²/(2v) is extended continuously by zero at v = 0.
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open Filter Topology MeasureTheory Real PacketScattering

def radial (m w c v : ℝ) :=
  v / (2*(2*π)^3) * PacketScattering.one (energy m w c v)

theorem shell_densities (m w c v : ℝ) :
    radial m w c v = v^2 * PacketScattering.one v *
      PacketScattering.one (energy m w c v) := by
  by_cases h : v = 0
  · simp [radial,h]
  unfold radial PacketScattering.one
  field_simp

def cumulative (m w c H : ℝ) := ∫ v in (0:ℝ)..root m w c H, radial m w c v
def phase (m w c : ℝ) :=
  radial m w c (outgoing m w c) * ((m+w-outgoing m w c)/(m+w-w*c))

variable {m w c : ℝ}

theorem phase_limit (hm : 0 < m) (hw : 0 < w) (hc : c^2 ≤ 1) :
    Tendsto (fun δ => (cumulative m w c (m+w+δ) - cumulative m w c (m+w)) / δ)
      (𝓝[>] 0) (𝓝 (phase m w c)) := by
  have hc' : c ≤ 1 := by nlinarith
  have hh : w*c < m+w := by nlinarith
  have hr : Continuous (radial m w c) := by
    have h (v : ℝ) : 0 < energy m w c v := Real.sqrt_pos.mpr (energy_pos hm hc w v)
    have h' : Continuous (energy m w c) := by unfold energy; fun_prop
    unfold radial PacketScattering.one
    exact Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
      (fun v => by have := h v; positivity))
  have ht := intervalIntegral.integral_hasDerivAt_right
    (hr.intervalIntegrable 0 (root m w c (m+w))) (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt
  have h : HasDerivAt (cumulative m w c) (phase m w c) (m+w) := by
    unfold phase
    rw [← (central hm hw hc').2.2.2.2]
    exact ht.comp _ (root_derivative hh m)
  simpa only [smul_eq_mul,div_eq_inv_mul] using!
    h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)

def flux (m w : ℝ) := invariant (initial m) (w • ray 0 1)

theorem flux_value (hm : 0 < m) (hw : 0 < w) : flux m w = 4*m*w := by
  simp [flux,invariant,Wigner.interval,initial,ray,Forces.vec4_2,Forces.vec4_3]
  ring_nf
  simp [Real.sqrt_mul,Real.sqrt_sq,hm.le,hw.le]


theorem laboratory (hm : 0 < m) (hw : 0 < w) (hc : c ≤ 1) :
    (2*π)^4 * phase m w c / flux m w = (outgoing m w c / w)^2 / (64*π^2*m^2) := by
  have hd := denom hm hw hc
  have h' : 0 < m+w-w*c := by linarith
  have ht := (central hm hw hc).2.1
  have he : 0 < m+w-outgoing m w c := by linarith
  rw [phase,radial,PacketScattering.one,energy_value hm hw hc,flux_value hm hw]
  field_simp
  unfold outgoing
  field_simp
  ring


end
end FromAxioms.Compton
