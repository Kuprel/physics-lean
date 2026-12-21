import checks.CheckGapFrames
import math.ChargeStrip

/-!
# The real boundary of the strip is a symmetric difference of three readings
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis WilsonTime Real
variable {m a b c r s t : ℝ} {w : Word T}

open ChargeDecay

def modeAt (x p : Spacetime) := Complex.exp ((⟪p,x⟫_ℝ:ℂ)*Complex.I)

theorem mode_shift (x p : Spacetime) (t : ℝ) :
    modeAt (x+along t) p = modeAt x p * mode t (p 3) := by
  have j : ⟪p,along t⟫_ℝ = t*p 3 := by
    simp only [along,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial]
    rfl
  rw [modeAt,inner_add_right,j,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem wave_radial (r s t : ℝ) (p : Spacetime) :
    ChargeDecay.wave r t s p = modeAt (radial r s) p * (multiplier t p : ℂ) := by
  have j : ⟪p,radial r s⟫_ℝ = r * B s p 0 := by
    rw [radial,real_inner_smul_right,← inner_shift,EuclideanSpace.inner_single_right]
    simp
  rw [wave_low,modeAt,j]
  rfl

theorem wave_difference (r s t : ℝ) (p : Spacetime) :
    2 * ChargeDecay.wave r t s p =
      (modeAt (radial r s) p - modeAt (radial r s+along t) p) +
      (modeAt (radial r s) p - modeAt (radial r s+along (-t)) p) := by
  have j : 2 * ((cos (t*p 3):ℝ):ℂ) = mode t (p 3) + mode (-t) (p 3) := by
    rw [Complex.ofReal_cos,Complex.two_cos,mode,mode,neg_mul t (p 3),Complex.ofReal_neg]
  rw [wave_radial,mode_shift,mode_shift,multiplier,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -modeAt (radial r s) p * j

theorem mode_integrable (ν : Measure V) [IsFiniteMeasure ν] (x : Spacetime) :
    Integrable (modeAt x) ν := by
  refine Integrable.of_bound (by unfold modeAt; fun_prop) 1 ?_
  filter_upwards with p
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem difference_formula (ν : Measure V) [IsFiniteMeasure ν] (r s t : ℝ) :
    2 * response ν r t s =
      (charFun ν (radial r s) - charFun ν (radial r s+along t)) +
      (charFun ν (radial r s) - charFun ν (radial r s+along (-t))) := by
  have j (x : Spacetime) : charFun ν x = ∫ p, modeAt x p ∂ν := rfl
  rw [response,← integral_const_mul]
  simp_rw [wave_difference,j]
  have i (x : Spacetime) : Integrable (fun p => modeAt (radial r s) p - modeAt x p) ν :=
    (mode_integrable ν (radial r s)).sub (mode_integrable ν x)
  rw [integral_add (i _) (i _),integral_sub (mode_integrable _ _) (mode_integrable _ _),
    integral_sub (mode_integrable _ _) (mode_integrable _ _)]

theorem difference_bound (ν : Measure V) [IsFiniteMeasure ν] {d : ℝ}
    (u : ‖charFun ν (radial r s+along t) - charFun ν (radial r s)‖ ≤ d)
    (v : ‖charFun ν (radial r s+along (-t)) - charFun ν (radial r s)‖ ≤ d) :
    ‖response ν r t s‖ ≤ d := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  conv_lhs => rw [← show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,← norm_mul,difference_formula]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (charFun ν (radial r s)),norm_sub_rev (charFun ν (radial r s)),two_mul]
  exact add_le_add u v

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.modeAt
#print axioms WilsonPublicCheck.Charge.mode_shift
#print axioms WilsonPublicCheck.Charge.wave_radial
#print axioms WilsonPublicCheck.Charge.wave_difference
#print axioms WilsonPublicCheck.Charge.mode_integrable
#print axioms WilsonPublicCheck.Charge.difference_formula
#print axioms WilsonPublicCheck.Charge.difference_bound
