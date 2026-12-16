import FromAxioms.InvariantChannels

/-!
# The beam flux as a Jacobian of energy conservation

Fix the total spatial momentum and the transverse momentum of the
first particle. The remaining longitudinal momentum z is traded for
total energy on an injective branch. Including both state factors,
the Jacobian at collinear beam momenta is the invariant flux.
-/
namespace FromAxioms.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform
open Matrix Wigner

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Four := Fin 4 → ℝ

def energy (m : ℝ) (u : Plane) (z : ℝ) := √(m^2 + ‖u‖^2 + z^2)
def total (a b : ℝ) (u v : Plane) (P z : ℝ) := energy a u z + energy b v (P-z)
def speed (a b : ℝ) (u v : Plane) (P z : ℝ) :=
  z/energy a u z - (P-z)/energy b v (P-z)

def flux (a b : ℝ) (u v : Plane) (P z : ℝ) :=
  4 * energy a u z * energy b v (P-z) * |speed a b u v P z|

theorem energy_derivative {m z : ℝ} {u : Plane} (h : 0 < energy m u z) :
    HasDerivAt (energy m u) (z / energy m u z) z := by
  have hp := Real.sqrt_pos.mp h
  have hd := (((hasDerivAt_id' z).pow 2).const_add (m^2+‖u‖^2)).sqrt hp.ne'
  unfold energy
  convert hd using 1
  all_goals try rfl
  norm_num
  ring

theorem derivative {a b P z : ℝ} {u v : Plane}
    (h : 0 < energy a u z) (k : 0 < energy b v (P-z)) :
    HasDerivAt (total a b u v P) (speed a b u v P z) z := by
  simpa [speed,sub_eq_add_neg,Function.comp_def] using!
    (energy_derivative h).add ((energy_derivative k).comp z ((hasDerivAt_id' z).const_sub P))

def invariant (p k : Four) :=
  4 * √(((interval (p+k) - interval p - interval k)/2)^2 - interval p * interval k)

theorem invariant_frame {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsFrame Λ) (p k : Four) :
    invariant (Λ *ᵥ p) (Λ *ᵥ k) = invariant p k := by
  rw [invariant,invariant,← Matrix.mulVec_add,h.interval_mulVec,h.interval_mulVec,h.interval_mulVec]

def axial (m z : ℝ) : Four := ![energy m 0 z,0,0,z]

theorem axial_shell (m z : ℝ) : interval (axial m z) = -m^2 := by
  simp [interval,axial,energy,Real.sq_sqrt (by positivity : 0 ≤ m^2+z^2)]

theorem axial_flux {a b P z : ℝ} (h : 0 < energy a 0 z) (k : 0 < energy b 0 (P-z)) :
    flux a b 0 0 P z = invariant (axial a z) (axial b (P-z)) := by
  have he (A B x y : ℝ) : ((-(A+B)^2+(x+y)^2 - (-A^2+x^2) - (-B^2+y^2))/2)^2 -
      (-A^2+x^2)*(-B^2+y^2) = (x*B-y*A)^2 := by ring
  simp only [flux,speed,invariant,interval,axial,Pi.add_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,he,Real.sqrt_sq_eq_abs]
  rw [div_sub_div _ _ h.ne' k.ne',abs_div,abs_of_pos (mul_pos h k)]
  field_simp


def one (E : ℝ) := 1/(2*E*(2*π)^3)
def incoming (F : ℝ) := 1/((2*π)^6 * F)

/-- Trade the last incoming spatial integration for dE. Translation
from the second momentum to total spatial momentum has determinant 1.
The formula works with complex amplitudes or real probabilities. -/
theorem energy_chart {a b P : ℝ} {u v : Plane} {s : Set ℝ} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < energy a u z) (hb : ∀ z ∈ s, 0 < energy b v (P-z))
    (hj : ∀ z ∈ s, speed a b u v P z ≠ 0) (hi : InjOn (total a b u v P) s)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) :
    (∫ E in total a b u v P '' s,
        let z := Function.invFunOn (total a b u v P) s E
        incoming (flux a b u v P z) • f z) =
      ∫ z in s, (one (energy a u z) * one (energy b v (P-z))) • f z := by
  rw [integral_image_eq_integral_abs_deriv_smul hs
    (fun z hz => (derivative (ha z hz) (hb z hz)).hasDerivWithinAt) hi]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [hi.leftInvOn_invFunOn hz,smul_smul]
  congr 1
  have h := ha z hz
  have h' := hb z hz
  have k := abs_pos.mpr (hj z hz)
  unfold incoming flux one
  field_simp
  ring


end
end FromAxioms.PacketScattering
