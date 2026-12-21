import math.DampedPole
import math.DampedScale
import math.LaplaceBind

/-!
# Recovering all singular weights from reduced energy readings

On every set of zero Lebesgue measure the reduced law agrees
with the original invariant mass law multiplied by an explicit
coefficient. The coefficient is positive at every positive mass.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem bind_representation (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    Represents (reduced A) (μ.bind family) := by
  refine bind_law (W:=wave) measurable_family
    ((MassLaplace.supported.mp a.support).mono fun _ h => family_law h)
    (fun _ p => (kernel_finite a 2 p).const_mul _) ?_
  intro t p
  simp only [wave,reduced,d.inversion a p,RadialShell.total,integral_const_mul]

theorem superposition (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) :
    ν = μ.bind family := r.unique (bind_representation d a)

theorem singular (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) (s : MeasurableSet B) (z : volume B = 0) :
    ν B = weighted μ amplitude B := by
  rw [superposition d a r,Measure.bind_apply s measurable_family.aemeasurable,
    weighted,withDensity_apply _ s,← lintegral_indicator s]
  refine lintegral_congr_ae ?_
  filter_upwards [MassLaplace.supported.mp a.support] with x h
  exact wave_on_null h (family_law h) s z

theorem singletons (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) (m : ℝ) :
    ν {m} = ENNReal.ofReal (amplitude m) * μ {m} := by
  rw [singular d a r (measurableSet_singleton _) (measure_singleton _),
    weighted,withDensity_apply _ (measurableSet_singleton _),lintegral_singleton]

theorem singleton_real (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) (m : ℝ) :
    ν.real {m} = amplitude m * μ.real {m} := by
  rw [measureReal_def,measureReal_def,singletons d a r,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (amplitude_nonneg _)]

theorem amplitude_measurable : Measurable amplitude :=
  (show Measurable (fun m : ℝ => 15*m^2) by fun_prop).mul (MassProfile.measurable 0).measurable

end
end Theory.DampedRadial
