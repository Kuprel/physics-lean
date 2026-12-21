import checks.CheckTraceDisplacement
import math.PointTranslate

/-!
# Interference of two translated trace insertions

The difference of the two states reads one cosine in the joint spectrum
of the original state. This identity holds before taking the sharp limit.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open PointSpectrum TraceHeat

theorem transfer (T : Hierarchy C) (t z : Spacetime) (v : T.H.carrier) :
    T.theory.translations.operator t (T.theory.translations.operator z v) =
      T.theory.translations.operator (t+z) v := by
  rw [← ContinuousLinearMap.comp_apply,T.theory.translations.add]

theorem diagonal_difference (h : T.Reconstructed) (v : T.H.carrier) (z : Spacetime) :
    T.theory.energyMomentum.diagonal (v-T.theory.translations.operator z v) =
    differenceLaw (T.theory.energyMomentum.diagonal v) z := by
  let := factor_finite (T.theory.energyMomentum.diagonal v) z
  apply Measure.ext_of_charFun
  funext t
  have a (u : Spacetime) : T.theory.translations.operator u v =
      T.theory.translations.operator z (T.theory.translations.operator (u-z) v) := by
    rw [transfer,add_comm z,sub_add_cancel]
  rw [difference_char]
  simp only [h.axioms.w0.spectralRepresentation]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,transfer]
  conv_lhs =>
    rhs
    lhs
    rhs
    rw [a t]
  conv_lhs =>
    rhs
    rhs
    rhs
    rw [a (t+z),add_sub_cancel_right]
  rw [unitary_inner,unitary_inner]

def attenuation (r : ℝ) (p : Spacetime) := Real.exp (-r * max 0 (time p))

theorem att_positive (r : ℝ) (p : Spacetime) : 0 ≤ attenuation r p :=
  (Real.exp_pos _).le

theorem att_bound {r : ℝ} (a : 0 ≤ r) (p : Spacetime) : attenuation r p ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (le_max_left _ _))

theorem att_integrable {r : ℝ} (a : 0 ≤ r) (μ : Measure Spacetime) [IsFiniteMeasure μ] :
    Integrable (attenuation r) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold attenuation time; fun_prop)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (att_positive _ _)]
  exact att_bound a _

theorem att_smooth (h : T.Reconstructed) (v : T.H.carrier) (r : ℝ) (f : Spacetime → ℝ) :
    (∫ p, f p * attenuation r p ∂T.theory.energyMomentum.diagonal ((valid T).apply halfStep v)) =
    ∫ p, f p * Real.exp (-(1+r)*time p) ∂T.theory.energyMomentum.diagonal v := by
  change (∫ p, f p * attenuation r p ∂(spectrum T).diag _) = _
  rw [(valid T).law,integral_withDensity_eq_integral_toReal_smul
    (halfStep.meas.pow_const 2).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [cone_ae h v] with p hp
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,half_square hp,attenuation,
    max_eq_right ((norm_nonneg (spatial p)).trans hp),mul_left_comm,← Real.exp_add]
  congr 2
  ring

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.transfer
#print axioms WilsonPublicCheck.Trace.diagonal_difference
#print axioms WilsonPublicCheck.Trace.attenuation
#print axioms WilsonPublicCheck.Trace.att_positive
#print axioms WilsonPublicCheck.Trace.att_bound
#print axioms WilsonPublicCheck.Trace.att_integrable
#print axioms WilsonPublicCheck.Trace.att_smooth
