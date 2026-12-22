import math.DampedEquation
import math.LaplaceSpread
import math.LaplaceContinuum
import math.DampedSingle
import math.EnergyLeading

/-!
# The reduced law of a pure mass

There is an atom of known size at each positive input mass.
Every other contribution is absolutely continuous. At zero mass
the atom coefficient vanishes.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem amplitude_nonneg (m : ℝ) : 0 ≤ amplitude m :=
  mul_nonneg (by positivity) (MassProfile.nonneg _ _)

theorem wave_edge (h : 0 ≤ m) (r : Represents (wave m) ν) :
    ν (Iio t) = 0 ↔ t ≤ m := by
  simpa only [particle_rate h] using
    (threshold (m:=t) (sixth_particle h) (particle_law h) r)

theorem wave_atom (h : 0 ≤ m) (r : Represents (wave m) ν) :
    ν {m} = ENNReal.ofReal (amplitude m) := by
  have w := atom (sixth_particle h) (particle_law h) r
  rw [residueAt,particle_rate h,measureReal_def,measureReal_def,Measure.dirac_apply'
    _ (measurableSet_singleton _),indicator_of_mem (mem_singleton _),Pi.one_apply,ENNReal.toReal_one,one_mul] at w
  have v := ne_top_of_le_ne_top (r.finite_below m)
    (measure_mono (show ({m} : Set ℝ) ⊆ Iic m from singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)))
  rw [amplitude,← w,ENNReal.ofReal_toReal v]

end
end Theory.DampedRadial
