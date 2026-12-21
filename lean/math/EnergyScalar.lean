import math.EnergyDimension
import math.EnergyReading
import math.AbelInversion

/-!
# A four-dimensional scalar profile for the energy measure

Integrate the energy twice against radial distance. This sends
its fourth spatial moment to an ordinary line integral, which
has already been inverted on decaying radial functions.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}

def scalar (A : Data) (t : ℝ) := primitive (primitive A.Y) t / 15

theorem Sixth.first (d : Sixth A) : Decay 4 (primitive A.Y) :=
  d.decay.down (n:=4) (by decide)

theorem Sixth.second (d : Sixth A) : Decay 2 (primitive (primitive A.Y)) :=
  d.first.down (n:=2) (by decide)

theorem Sixth.scalar_profile (d : Sixth A) : RadialTrace.Profile (scalar A) := by
  have a := d.second.profile (by decide) (d.first.anti (n:=2) (by decide))
  refine ⟨a.continuous.div_const _,fun r q => div_nonneg (a.nonneg r q) (by norm_num),
    fun r p s q b => div_le_div_of_nonneg_right (a.anti p q b) (by norm_num),?_⟩
  simpa only [zero_div] using! a.decay.div_const (15:ℝ)

theorem Sixth.lines (d : Sixth A) : RadialTrace.FiniteLines (scalar A) := by
  intro t p
  have j := d.second.spatial (n:=0) Even.zero p
  simp only [pow_zero,one_mul] at j
  exact j.div_const 15

theorem Sixth.line (d : Sixth A) (p : 0 < t) :
    RadialTrace.line (scalar A) t = 2/45 * ∫ r in Ioi (0:ℝ), r^4*A.field t r := by
  have u := d.decay.lower (n:=2) even_two p
  have v := d.first.lower (n:=0) Even.zero p
  norm_num at u v
  rw [RadialTrace.line,RadialTrace.even_integral (fun r => by rw [RadialTrace.even])]
  change 2 * (∫ r in Ioi (0:ℝ), primitive (primitive A.Y) (radius t r) / 15) =
    2/45 * ∫ r in Ioi (0:ℝ), r^4*A.Y (radius t r)
  rw [u,v,integral_div]
  ring

theorem Sixth.scalar_reading (d : Sixth A) (p : 0 < t) :
    RadialTrace.reading (scalar A) t = reading A t := by
  rw [RadialTrace.reading,d.line p,reading]
  ring

theorem Sixth.law (d : Sixth A) {μ : Measure ℝ} (r : LaplaceTests.Represents (reading A) μ) :
    MassUV.Law (scalar A) μ := by
  refine ⟨MassLaplace.supported.mpr r.support,RadialTrace.integrable_kernel r,fun _ p => ?_⟩
  refine RadialTrace.injective d.scalar_profile (RadialTrace.mixture_profile r)
    d.lines (fun _ q => (RadialTrace.mixture_line r q).1) ?_ p
  intro t q
  rw [(RadialTrace.mixture_line r q).2,← d.scalar_reading q,RadialTrace.reading]
  field_simp

theorem Admissible.unique (d : Admissible A) :
    ∃! μ, LaplaceTests.Represents (reading A) μ := by
  obtain ⟨μ,r⟩ := d.measure
  exact ⟨μ,r,fun _ h => RadialTrace.unique (d.power.law h) (d.power.law r)⟩

end
end Theory.RadialEnergy
