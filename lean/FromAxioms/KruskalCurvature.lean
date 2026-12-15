import FromAxioms.KruskalMetric

/-!
# Curvature at the singular boundary

Use the sectional curvature in the symmetry sphere. Its value is the
angular Riemann component divided by the squared polar scale, so divergence
cannot come from the vanishing size of the angular coordinate vectors.
-/
namespace FromAxioms.KruskalCurvature
noncomputable section
open Set Filter Real Topology KruskalRadius Curvature AntiDeSitter
open Schwarzschild hiding radius

def angular (R : ℝ) :=
  curvature frame (leviCivita frame
    (ingoing (constFn (R/2)) (expCoord 1 1) (expCoord 1 (-1)) sine)
    (ingoingInverse (constFn (R/2)) (expCoord 1 (-1)) coshFn)) 3 2 3 2

theorem angular_value (R : ℝ) (p : Fin 4 → ℝ) :
    (angular R : (Fin 4 → ℝ) → ℝ) p =
      R * (exp (p 1))⁻¹ ^ 3 * (exp (p 1))^2 := by
  rw [angular, ingoing_curvature_eq _ _ _ _ _ _ _ (ingoing_smooth_chart (R/2))]
  simp [sectional, ingoing]
  change R/2 * exp (-1 * p 1)^3 * 2 * exp (1 * p 1)^2 = _
  rw [neg_one_mul, exp_neg, one_mul]
  ring

def tidal (R : ℝ) (z : Plane) :=
  (angular R : (Fin 4 → ℝ) → ℝ) ![0, log (radius R z), 0, 0] / (radius R z)^2

theorem tidal_eq {R : ℝ} (hR : 0 < R) {z : Plane} (hz : z ∈ region) :
    tidal R z = R / (radius R z)^3 := by
  have hr := mul_pos hR (positive hz)
  rw [tidal, angular_value]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, radius, exp_log hr]
  have hx := positive hz
  field_simp

theorem finite_at_horizon {R : ℝ} (hR : 0 < R) {z : Plane}
    (hz : z ∈ region) (hp : z.1 = 0 ∨ z.2 = 0) :
    tidal R z = 1 / R^2 := by
  rw [tidal_eq hR hz, (crossing hR hz).mpr hp]
  field_simp

theorem blowup {ι : Type*} {l : Filter ι} {z : ι → Plane} {R : ℝ} (hR : 0 < R)
    (hd : ∀ᶠ i in l, z i ∈ region) (ht : Tendsto (fun i => (z i).1 * (z i).2) l (𝓝 1)) :
    Tendsto (fun i => tidal R (z i)) l atTop := by
  have h := ((center hd ht).inv_tendsto_nhdsGT_zero).const_mul_atTop (inv_pos.mpr hR)
  refine ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp h |>.const_mul_atTop hR).congr' ?_
  filter_upwards [hd] with i hi
  simp only [Function.comp_apply, Pi.inv_apply, tidal_eq hR hi, radius, div_eq_mul_inv]
  rw [← mul_inv, inv_pow]

end
end FromAxioms.KruskalCurvature
