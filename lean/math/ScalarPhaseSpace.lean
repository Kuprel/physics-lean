import Mathlib
import math.Irreducible

/-!
# Two-body phase space for equal massive particles

E denotes the center-of-mass energy. After the spatial delta fixes
opposite momenta, the two shell factors and the conservation factor
(2π)⁴ leave dΩ r²dr / ((2π)² 4(m²+r²)). The energy delta is the limit
of windows [E,E+ε] of height 1/ε. The identical-particle factor is
applied separately to the cut.
-/
namespace Theory.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open Real Set

def radius (m E : ℝ) := √(E^2/4-m^2)
def beta (m E : ℝ) := 2 * radius m E / E
def radial (m r : ℝ) := r^2 / (4*(m^2+r^2))

def cumulative (m E : ℝ) :=
  (∫ _u : ℝ in (-1)..1, ∫ _φ : ℝ in 0..(2*π),
    ∫ r in (0:ℝ)..radius m E, radial m r) / (2*π)^2

def phaseWindow (m E ε : ℝ) := (cumulative m (E+ε) - cumulative m E) / ε

theorem angular (m E : ℝ) :
    cumulative m E = (∫ r in (0:ℝ)..radius m E, radial m r) / π := by
  rw [cumulative,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

variable {m E : ℝ}

theorem above (hm : 0 < m) (hE : 2*m < E) : 0 < E^2/4-m^2 := by
  nlinarith [mul_pos (sub_pos.mpr hE) (show 0 < E + 2*m by linarith)]

theorem radius_sq (hm : 0 < m) (hE : 2*m < E) : radius m E ^ 2 = E^2/4 - m^2 :=
  Real.sq_sqrt (above hm hE).le

theorem radius_deriv (hm : 0 < m) (hE : 2*m < E) :
    HasDerivAt (radius m) (E / (4 * radius m E)) E := by
  have h := ((((hasDerivAt_id' E).pow 2).div_const 4).sub_const (m^2)).sqrt (above hm hE).ne'
  apply h.congr_deriv
  unfold radius
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem beta_bounds (hm : 0 < m) (hE : 2*m < E) : 0 < beta m E ∧ beta m E < 1 := by
  have hp : 0 < E := by linarith
  have hr := Real.sqrt_pos.mpr (above hm hE)
  change 0 < radius m E at hr
  rw [beta]
  refine ⟨by positivity,(div_lt_iff₀ hp).mpr ?_⟩
  nlinarith [radius_sq hm hE,sq_pos_of_pos hm]

theorem radial_cont (hm : 0 < m) : Continuous (radial m) := by
  unfold radial
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun r => by positivity)

theorem phase_density (hm : 0 < m) (hE : 2*m < E) :
    HasDerivAt (cumulative m) (beta m E / (8*π)) E := by
  have hc := radial_cont hm
  have ht := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (radius m E)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [show cumulative m = _ from funext (angular m)]
  apply ((ht.comp E (radius_deriv hm hE)).div_const π).congr_deriv
  have hp : 0 < E := by linarith
  have hr : 0 < radius m E := Real.sqrt_pos.mpr (above hm hE)
  rw [radial,beta,show m^2 + radius m E ^ 2 = E^2/4 by linarith [radius_sq hm hE]]
  field_simp
  ring

theorem phase_space (hm : 0 < m) (hE : 2*m < E) :
    Tendsto (phaseWindow m E) (𝓝[>] 0) (𝓝 (beta m E / (8*π))) := by
  unfold phaseWindow
  simpa only [smul_eq_mul,div_eq_inv_mul] using!
    (phase_density hm hE).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)


end
end Theory.Optical
