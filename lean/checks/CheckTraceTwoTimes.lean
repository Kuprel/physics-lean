import checks.CheckTraceSharpHeat
import math.MassPairRate

/-!
# An exact mass-independent two-time test for the lightest scalar

One fixed heat operator is tested on compact field spans. The large
times enter only through the two consecutive readings of the trace.
No candidate mass, positive spectral gap or reference weight is an
input to the test.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open PointSpectrum Motion Real
variable {H : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel H)

open MassLaplace
variable {η : ℝ}

theorem scalar_positive (n : ℕ) : 0 < scalarData M n := by
  have r := mass_reading M
  have p : 0 < (n+1:ℝ) := by positivity
  rw [scalarData,observations,r.value _ p]
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (r.finite _ p)).mpr
  have e : Function.support (fun x : ℝ => exp (-(n+1:ℝ)*x)) = univ :=
    eq_univ_of_forall fun x => (exp_pos _).ne'
  rw [e]
  apply pos_iff_ne_zero.mpr
  intro b
  have k := (projection_zero M MeasurableSet.univ).mpr b
  rw [component,preimage_univ,M.hierarchy.theory.energyMomentum.univ,
    ContinuousLinearMap.id_apply] at k
  exact point_ne_zero M k

def two_times (η : ℝ) (n : ℕ) :=
  boundOn M.hierarchy ((1-exp (-η*(n+1:ℝ)))*scalarData M n) (scalarData M (n+1))

theorem pair_test_iff (p : 0 < η) (n : ℕ) :
    two_times M η n ↔
      (1-exp (-η*(n+1:ℝ))) * exp (-threshold M) * scalarData M n ≤ scalarData M (n+1) := by
  have j := sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (show 0 ≤ (n+1:ℝ) by positivity)))
  rw [two_times,sharp_heat M (mul_nonneg j (scalar_positive M _).le),mul_right_comm]

theorem two_times_isolated (p : 0 < η) (b : ∃ᶠ n in atTop, two_times M η n) :
    isolated (mass M) (threshold M) (η/2) := by
  apply tracks_isolated (regular_of_repr (mass_reading M)) (mass_bound M) (half_pos p)
  refine b.mono fun n v => (tracks_iff (mass_reading M) _ _ _).mp ?_
  have g : exp (-η*(n+1:ℝ)) < exp (-(η/2)*(n+1:ℝ)) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_left g 1) (exp_pos _)) (scalar_positive M _))
    ((pair_test_iff M p n).mp v)

theorem eventual_test (p : 0 < η) (b : isolated (mass M) (threshold M) η) :
    ∀ᶠ n in atTop, two_times M (η/2) n := by
  filter_upwards [tracks_eventually (regular_of_repr (mass_reading M)) b p] with n u
  exact (pair_test_iff M (half_pos p) n).mpr
    ((tracks_iff (mass_reading M) _ _ _).mpr u).le

theorem two_times_criterion :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel H => N.spectrum) mass ↔
      ∃ N : MatchedModel H, ∃ η : ℝ, 0 < η ∧ ∃ᶠ n in atTop, two_times N η n := by
  rw [endpoint_iff (H:=H)]
  exact ⟨fun ⟨N,_,p,b⟩ => ⟨N,_,half_pos p,(eventual_test N p b).frequently⟩,
    fun ⟨N,_,p,b⟩ => ⟨N,_,half_pos p,two_times_isolated N p b⟩⟩

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.scalar_positive
#print axioms WilsonPublicCheck.Trace.two_times
#print axioms WilsonPublicCheck.Trace.pair_test_iff
#print axioms WilsonPublicCheck.Trace.two_times_isolated
#print axioms WilsonPublicCheck.Trace.eventual_test
#print axioms WilsonPublicCheck.Trace.two_times_criterion
