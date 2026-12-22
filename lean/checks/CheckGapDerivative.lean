import checks.CheckGapCost
import math.ChargeSlope
import physics.BulkDistribution

/-!
# The derivative of a translated field on the common domain
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay TraceHeat WilsonTime Metric
open scoped ContDiff
variable {d R s : ℝ} {n : ℕ}

def shifted (m : YangMills.TestFunction) (t : ℝ) := SchwartzMoves.move (along t) m

theorem shifted_zero (m : YangMills.TestFunction) : shifted m 0 = m := by
  apply SchwartzMap.ext
  intro x
  change m (x-along 0) = m x
  rw [along_eq 0,zero_smul,sub_zero]

theorem shifted_slope (m : YangMills.TestFunction) :
    Tendsto (ChargeDecay.slope (shifted m) 0) (𝓝[≠] 0) (𝓝 (dt m)) := by
  have a : Continuous along := by
    rw [show along = fun t => t • along 1 from funext along_eq]
    fun_prop
  have c : Continuous (shifted (dt m)) := (SchwartzMoves.orbit _).comp a
  rw [← shifted_zero (dt m)]
  apply ChargeDecay.tendsto c
  intro x s
  have e : HasDerivAt (fun t => x-along t) (-along 1) s := by
    rw [show (fun t => x-along t) = fun t : ℝ => x-t • along 1 from
      funext fun t => by rw [along_eq t]]
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (along 1)).const_sub x
  have j := (m.hasFDerivAt _).comp_hasDerivAt s e
  rw [map_neg] at j
  exact j

theorem field_derivative (h : T.Reconstructed) (a : T.labels.carrier)
    (m : YangMills.TestFunction) (v : T.theory.fields.domain) :
    HasDerivAt (fun t => (T.theory.fields.field a (shifted m t) v).val)
      (T.theory.fields.field a (dt m) v).val 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let F := fun t => (T.theory.fields.field a t v).val
  have k : Continuous F := h.axioms.w1.domain.tempered a v
  refine ((k.tendsto (dt m)).comp (shifted_slope m)).congr fun t => ?_
  simp only [Function.comp_apply,F,ChargeDecay.slope,
    RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,map_sub,LinearMap.smul_apply,
    LinearMap.sub_apply,Submodule.coe_smul,Submodule.coe_sub]

theorem pull_field (h : T.Reconstructed) (P : Phases T) (t : ℝ) (a : T.labels.carrier)
    (m : YangMills.TestFunction) (v : T.theory.fields.domain) :
    T.theory.translations.operator (along t) (T.theory.fields.field a m v).val =
      (T.theory.fields.field a (shifted m t) (move h (along t) v)).val := by
  have e : T.theory.poincare.onTests (T.theory.poincare.pureTranslation (along t)) m =
      shifted m t := SchwartzMap.ext fun x => translated T _ _ x
  have g := h.axioms.w2.fieldCovariance (T.theory.poincare.pureTranslation (along t)) a m v
  rw [translations_selected P,e] at g
  rw [← T.theory.translationCompatibility]
  refine g.trans (congrArg (fun w => (T.theory.fields.field a (shifted m t) w).val) ?_)
  exact Subtype.ext (congrArg (fun f : T.H.Operator => f v.val)
    (T.theory.translationCompatibility (along t)))

theorem shift_adjoint (m : YangMills.TestFunction) (t : ℝ) :
    conjugateTest (shifted m t) = shifted (conjugateTest m) t := rfl

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.shifted
#print axioms WilsonPublicCheck.Charge.shifted_zero
#print axioms WilsonPublicCheck.Charge.shifted_slope
#print axioms WilsonPublicCheck.Charge.field_derivative
#print axioms WilsonPublicCheck.Charge.pull_field
#print axioms WilsonPublicCheck.Charge.shift_adjoint
