import math.EnergyBoundary
import math.EnergyLaplace

/-!
# Extracting the sixth spatial moment

Differentiate a single expression containing the two primitives.
Their cross terms cancel, leaving the Gaussian test minus a
multiple of a positive sixth moment.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

def sixthTerm (A : Data) (a t r : ℝ) :=
  exp (-a*r^2)*(r^6*A.field t r)

def moment6 (A : Data) (a t : ℝ) := ∫ r in Ioi (0:ℝ), sixthTerm A a t r

theorem field_cont (A : Data) (p : 0 < t) : Continuous (A.field t) :=
  continuous_iff_continuousAt.mpr fun r => (A.field_diff p r).continuousAt

theorem sixth_finite (d : Sixth A) (p : 0 < t) (q : 0 < a) :
    Integrable (sixthTerm A a t) := by
  have f := field_cont A p
  refine ((integrable_exp_neg_mul_sq q).mul_const (t^6*A.Y t)).mono'
    (show Continuous (sixthTerm A a t) by unfold sixthTerm; fun_prop).aestronglyMeasurable ?_
  filter_upwards with r
  have g := field_pos A p r
  rw [sixthTerm,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (y_bound d p r) (exp_pos _).le

theorem bracket_diff (A : Data) (p : 0 < t) (a r : ℝ) :
    HasDerivAt (bracket A a t)
      (15*(weight a r*A.response t r)-4*a^2*sixthTerm A a t r) r := by
  have b := (((hasDerivAt_id' r).pow 2).const_mul (-a)).exp
  have v := (A.flux_diff p r).add ((A.mass_diff p r).const_mul (2*a))
  refine (b.mul v).congr_deriv ?_
  simp only [weight,sixthTerm,Data.mass,Pi.add_apply,Pi.pow_apply]
  ring

theorem bracket_drop (A : Data) (p : 0 < t) (q : 0 < u) (a r : ℝ) :
    HasDerivAt (fun s => bracket A a t s - bracket A a u s)
      (15*(weight a r*(A.response t r-A.response u r)) -
        4*a^2*(sixthTerm A a t r - sixthTerm A a u r)) r := by
  refine ((bracket_diff A p a r).sub (bracket_diff A q a r)).congr_deriv ?_
  ring

end
end Theory.RadialEnergy
