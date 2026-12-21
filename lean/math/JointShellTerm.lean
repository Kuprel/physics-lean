import math.JointShellSmooth
import math.JointShellPair

/-!
# Positive spectral terms in a linear identity

Both quadratic weights, squared mass and squared energy, are
integrable after one extra unit of damping. Keep their positive
multipliers explicit.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {t L : ℝ} {V : Set (ℝ × ℝ)}

structure Term (X : Type) [MeasurableSpace X] where
  D : Data X
  w : X → ℝ
  c : ℝ
  nonneg : 0 ≤ c
  weight : Power D 2 w
  pos : ∀ z, 0 ≤ w z

def massTerm (D : Data X) (c : ℝ) (p : 0 ≤ c) : Term X :=
  ⟨D,(fun z => D.mass z ^ 2),c,p,power_mass D 2,fun _ => sq_nonneg _⟩

def timeTerm (D : Data X) (c : ℝ) (p : 0 ≤ c) : Term X :=
  ⟨D,(fun z => D.E z ^ 2),c,p,by simpa only [one_mul] using (unit D).squares,
    fun _ => sq_nonneg _⟩

namespace Term
variable (A : Term X)

def reading (n : ℕ) (t : ℝ) (x : Vec) :=
  A.c * response A.D (fun z => A.w z * A.D.mass z ^ (2*n)) t x

theorem regular (n : ℕ) : Regular (A.reading n) :=
  (A.weight.multiply_mass (2*n)).regular.scale A.c

theorem next (n : ℕ) (q : 0 < t) (x : Vec) :
    laplacian (A.reading n) t x = A.reading (n+1) t x := by
  have a := A.weight.multiply_mass (2*n)
  unfold reading
  rw [a.regular.scale_lap A.c q x,physical a q]
  simp only [Nat.mul_succ,pow_add,mul_assoc]

def density (z : X) := A.c * (A.w z * exp (-A.D.E z))

theorem density_meas : Measurable A.density :=
  measurable_const.mul (A.weight.meas.mul A.D.energy.neg.exp)

theorem density_pos (z : X) : 0 ≤ A.density z :=
  mul_nonneg A.nonneg (mul_nonneg (A.pos _) (exp_pos _).le)

theorem density_finite : Integrable A.density A.D.law := by
  unfold density
  simpa only [neg_one_mul] using (A.weight.finite zero_lt_one).const_mul A.c

def distribution :=
  (A.D.law.withDensity fun z => ENNReal.ofReal (A.density z)).map fun z => (A.D.mass z,A.D.E z)

theorem supported : Supported A.distribution := by
  have c : MeasurableSet {y : ℝ × ℝ | 0 ≤ y.1 ∧ y.1 ≤ y.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have j : IsFiniteMeasure (A.D.law.withDensity fun z => ENNReal.ofReal (A.density z)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal A.density_finite (ae_of_all _ A.density_pos)]
    exact ENNReal.ofReal_lt_top
  refine ⟨by unfold distribution; infer_instance,?_⟩
  apply (ae_map_iff (A.D.mass_meas.prodMk A.D.energy).aemeasurable c).mpr
  exact (ae_withDensity_iff A.density_meas.ennreal_ofReal).mpr
    (A.D.mass_le.mono fun _ h _ => ⟨sqrt_nonneg _,h⟩)

theorem integrated (u : MeasurableSet V) : A.distribution.real V =
    ∫ z in (fun z => (A.D.mass z,A.D.E z)) ⁻¹' V, A.density z ∂A.D.law := by
  rw [Measure.real,distribution,Measure.map_apply (A.D.mass_meas.prodMk A.D.energy) u,
    withDensity_apply _ ((A.D.mass_meas.prodMk A.D.energy) u),
    ← ofReal_integral_eq_lintegral_ofReal A.density_finite.integrableOn (ae_of_all _ A.density_pos),
    ENNReal.toReal_ofReal (integral_nonneg A.density_pos)]

end Term

end
end Theory.JointShell
