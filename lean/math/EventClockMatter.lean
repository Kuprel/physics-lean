import math.EventClockMetric

/-!
# Local clocks determine the effective source

Mass and radial pressure use only the inferred radii and first two
readings. Their first derivatives determine the density and transverse
pressure. At the photon sphere use derivatives from the outside.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Optics Orbital

namespace Factor
variable {G : Exterior} (U : Factor G) {r : ℝ}

theorem balance (p : √G.h < r) :
    HasDerivAt U.pressure
      (2*r*(U.D r*(3*G.A (r^2)+2*r^2*G.J (r^2))) +
        2*U.E r*(G.F (r^2)+2*r^2*G.A (r^2))) r := by
  have u := (hasDerivAt_id' r).pow 2
  have a := (G.first _ (inside p).le).comp (h:=fun s => s^2) r u
  have b := (G.second _ (inside p).le).comp (h:=fun s => s^2) r u
  apply (((U.deriv _ p).mul (a.add ((u.const_mul 2).mul b))).sub_const 1).congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

end Factor

namespace Clocks

variable {I : Type*} (P : I → Snapshot)
def mass (r : ℝ) := r*(1-radial P (r^2))
def pressure (r : ℝ) := radial P (r^2) + 2*r^2*extend P slope (r^2) - 1
def density := derivWithin (mass P) (Ici (√(edge P)))
def transverse (r : ℝ) :=
  r/2 * derivWithin (pressure P) (Ici (√(edge P))) r +
    (density P r+pressure P r)*r^2*gradient P (r^2)/2

namespace Survey
variable {G : Exterior} {U : Factor G} {P : I → Snapshot} {r : ℝ}
    (v : Survey P U) (m : Isolated U)

private theorem squared (b : √G.p ≤ r) : G.p ≤ r^2 := by
  simpa only [sq_sqrt G.p_pos.le] using pow_le_pow_left₀ (sqrt_nonneg G.p) b 2

include v m

theorem mass_eq (b : √G.p ≤ r) : mass P r = U.mass r := by
  rw [mass,Factor.mass,v.inverse_radial m (squared b),sqrt_sq ((sqrt_nonneg _).trans b)]

theorem observed_pressure (b : √G.p ≤ r) : pressure P r = U.pressure r := by
  rw [pressure,v.inverse_radial m (squared b),(v.derivatives m (squared b)).1,Factor.pressure,
    sqrt_sq ((sqrt_nonneg _).trans b)]
  ring

theorem density_eq (b : √G.p ≤ r) : density P r = U.density r := by
  rw [density,v.photon m]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici _ _ b)
  exact (U.mass_change ((Optics.peak G).trans_le b)).hasDerivWithinAt.congr_of_mem
    (fun _ k => v.mass_eq m k) b

theorem transverse_eq (b : √G.p ≤ r) : transverse P r = U.transverse r := by
  have p := (Optics.peak G).trans_le b
  have t := ((U.balance p).hasDerivWithinAt.congr_of_mem
    (fun _ (k : _ ∈ Ici (√G.p)) => v.observed_pressure m k) b).derivWithin (uniqueDiffOn_Ici _ _ b)
  rw [transverse,v.photon m,t,v.density_eq m b,v.observed_pressure m b,v.log_rate m (squared b),
    Factor.density,Factor.transverse]
  have h := lapse_pos p
  field_simp
  ring

theorem tensor (b : √G.p ≤ r) :
    r^2 • Radial.source r⁻¹ (G.F (r^2)) (U.D r) (r*G.A (r^2))
      (G.A (r^2)+2*r^2*G.J (r^2)) (U.E r) =
      ![-density P r,pressure P r,transverse P r,transverse P r] := by
  rw [v.density_eq m b,v.observed_pressure m b,v.transverse_eq m b]
  exact U.source_at ((sqrt_pos.mpr G.p_pos).trans_le b)

end Survey
end Clocks
end
end Theory.EventGeometry.Spherical.Radial
