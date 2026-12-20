import math.EventClockRatios

/-!
# Integrals in the inferred radial variable

Normalize the radius to 1 at vertical label 1. The two integrands
use only the probability tables. Their difference with the true
squared scale as multiplier integrates the radial pressure, which
is bounded in absolute value by the mass change under dominant energy.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {I : Type*} (P : I → Snapshot)

def step (t : ℝ) := relative P t * change P t
def high (t : ℝ) := (1 - atTag P intercept t)*step P t
def low (t : ℝ) := 3*atTag P slope t * relative P t^2 * step P t
def numerator := primitive 0 (high P)
def denominator := primitive 0 (low P)

theorem start : numerator P 1 = 0 ∧ denominator P 1 = 0 := by
  simp [numerator,denominator,primitive]

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Snapshot} {t : ℝ}
  (f : Survey P U) (s : ContinuousOn G.J (Ioi G.p))
include f s

theorem step_eq (p : 0 < t) :
    G.reference * step P t = G.orbitAt t / (2*G.speed t) := by
  have a := G.ref_pos
  rw [step,change,f.speed s p,f.ratios s p,← mul_assoc,mul_div_cancel₀ _ a.ne',div_eq_mul_inv]

theorem step_pos (p : 0 < t) : 0 < step P t := by
  have a := G.orbit_pos p
  have b := G.speed_pos p
  exact pos_of_mul_pos_right ((f.step_eq s p).symm ▸
    (show 0 < G.orbitAt t / (2*G.speed t) by positivity)) G.ref_pos.le

theorem step_cont (p : 0 < t) : ContinuousAt (step P) t := by
  have k := ((G.orbit_deriv p).continuousAt.div_const G.reference).congr
    ((eventually_gt_nhds p).mono fun _ v => (f.ratios s v).symm)
  exact k.mul (f.continuous_change s p)

theorem num_rate (p : 0 < t) : HasDerivAt (numerator P) (high P t) t := by
  apply primitive_rate _ p
  intro u a
  exact ((continuousAt_const.sub (f.continuous_intercept a)).mul (f.step_cont s a)).continuousWithinAt

theorem den_rate (p : 0 < t) : HasDerivAt (denominator P) (low P t) t := by
  apply primitive_rate _ p
  intro u a
  have k := ((G.orbit_deriv a).continuousAt.div_const G.reference).congr
    ((eventually_gt_nhds a).mono fun _ v => (f.ratios s v).symm)
  exact (((continuousAt_const.mul (f.continuous_slope a)).mul (k.pow 2)).mul
    (f.step_cont s a)).continuousWithinAt

theorem pressure_eq (p : 0 < t) :
    high P t - G.reference^2*low P t = -U.pressure (G.orbitAt t)*step P t := by
  obtain ⟨a,b⟩ := f.values_at p
  have v := G.ref_pos
  rw [high,low,a,b,f.ratios s p,Factor.pressure,div_pow,G.orbit_sq p,Exterior.Q]
  field_simp
  ring

theorem mass_rate (p : 0 < t) :
    HasDerivAt (fun u => U.mass (G.orbitAt u)/G.reference)
      (U.density (G.orbitAt t)*step P t) t := by
  have a := G.ref_pos
  have b := (Optics.peak G).trans (G.beyond_photon p)
  apply (((U.mass_change b).comp t (G.orbit_deriv p)).div_const _).congr_deriv
  rw [← f.step_eq s p]
  field_simp

theorem positive_margin (n : U.Dominant) (p : 0 < t) :
    (√G.h/G.reference) * (2*G.speed t)⁻¹ ≤ high P t := by
  have y := G.beyond_photon p
  have a := (Optics.peak G).trans y
  have v := G.ref_pos
  have z := G.orbit_pos p
  have k := U.bound n a
  have b := U.pos _ a
  have o := G.p_pos.trans (G.inverse_values p).1
  have m := G.rising _ (G.hp.trans (G.inverse_values p).1).le
  rw [Factor.mass,G.orbit_sq p] at k
  have w : √G.h ≤ G.orbitAt t * (1-atTag P intercept t) := by
    rw [(f.values_at p).2,Exterior.Q]
    linarith only [k,mul_pos (mul_pos z b) (mul_pos o m)]
  have c := G.speed_pos p
  rw [high,step,f.ratios s p,change,f.speed s p]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right w v.le)
    (inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) c)).le).trans_eq
  ring

end Survey
end
end Theory.EventGeometry.Spherical.Radial.Clocks
