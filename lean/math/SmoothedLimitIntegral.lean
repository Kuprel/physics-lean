import math.SmoothedLimitAverage

/-!
# A finite time average of the real-time evolution is a continuous function of the step

The evolution `U t` is not a continuous function of the step `T` at spectral
value zero, where the energy is infinite. Its integral over a bounded time
interval is. This is what makes time-smeared predictions stable.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Complex intervalIntegral
open scoped InnerProductSpace

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]

/-- The complex band calculus as a continuous complex linear map. -/
def ccL (M : Sample X E) : ComplexBand →L[ℂ] (E →L[ℂ] E) :=
  ⟨M.cc.toAlgHom.toLinearMap, M.cc_cont⟩

variable {M : Sample X E} (m : M.Cyclic)

theorem back_cont (x : E) : Continuous (fun t => (time m).U (-t) x) :=
  ((time m).strong x).comp continuous_neg

theorem back_int (x : E) (a b : ℝ) :
    IntervalIntegrable (fun t => (time m).U (-t) x) MeasureTheory.volume a b :=
  (back_cont m x).intervalIntegrable a b

/-- The time average of the backward evolution, as a bounded operator. -/
def timeAverage (a b : ℝ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in a..b, (time m).U (-t) x
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (back_int m x a b) (back_int m y a b)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    |b - a|
    (fun x => by
      change ‖∫ t in a..b, (time m).U (-t) x‖ ≤ |b - a| * ‖x‖
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const fun t _ => (LinearIsometryEquiv.norm_map _ _).le)

theorem timeAverage_apply (a b : ℝ) (x : E) :
    timeAverage m a b x = ∫ t in a..b, (time m).U (-t) x := rfl

theorem timeAverage_bound (a b : ℝ) (x : E) : ‖timeAverage m a b x‖ ≤ |b - a| * ‖x‖ := by
  rw [timeAverage_apply, mul_comm]
  exact norm_integral_le_of_norm_le_const fun t _ => (LinearIsometryEquiv.norm_map _ _).le

/-- The integral of the backward evolution over `[a,b]` is the band function `average a b`
of the step. The function vanishes at spectral value zero. -/
theorem average_time (a b : ℝ) : M.cc (average a b) = timeAverage m a b := by
  have c : Continuous fun t => bandPhase (-t) := bandPhase_cont.comp continuous_neg
  have i : IntervalIntegrable (fun t => bandPhase (-t)) MeasureTheory.volume a b :=
    c.intervalIntegrable a b
  have i' : IntervalIntegrable (fun t => M.cc (bandPhase (-t))) MeasureTheory.volume a b :=
    (M.cc_cont.comp c).intervalIntegrable a b
  have k : ⇑(M.cc (average a b)) = ⇑(timeAverage m a b) := by
    refine (dense m).equalizer (M.cc (average a b)).continuous
      (timeAverage m a b).continuous (funext fun y => ?_)
    change M.cc (average a b) (M.T y) = ∫ t in a..b, (time m).U (-t) (M.T y)
    calc M.cc (average a b) (M.T y)
        = M.cc (average a b * lift coord) y := by
          rw [map_mul, mul_apply_eq_comp, M.cc_coord]
      _ = M.cc (∫ t in a..b, bandPhase (-t)) y := by rw [average_eq]
      _ = (∫ t in a..b, M.cc (bandPhase (-t))) y := by
          have e : (∫ t in a..b, ccL M (bandPhase (-t))) = ccL M (∫ t in a..b, bandPhase (-t)) :=
            (ccL M).intervalIntegral_comp_comm i
          exact congrArg (fun L : E →L[ℂ] E => L y) e.symm
      _ = ∫ t in a..b, M.cc (bandPhase (-t)) y := ContinuousLinearMap.intervalIntegral_apply i' y
      _ = ∫ t in a..b, (time m).U (-t) (M.T y) := by
          congr 1
          funext t
          exact (bandPhase_apply m (-t) y).symm
  exact ContinuousLinearMap.ext (congrFun k)

theorem average_apply (a b : ℝ) (x : E) :
    M.cc (average a b) x = ∫ t in a..b, (time m).U (-t) x := by
  rw [average_time m]
  rfl

end Sample

end
end Theory.EuclideanWord
