import math.JointShellDensity
import math.JointShellUnique
import math.JointShellMoments

/-!
# Joint law of invariant mass and energy

The physical momentum projections and the Euclidean trace determine
the same finite measure on ordered pairs of mass and energy.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

open MassProfile

theorem shifted (n : ℕ) (t : ℝ) (y : ℝ × ℝ) :
    density 0 1 y * (coefficient n y * exp (-t*y.2)) = density n (1+t) y := by
  unfold density
  split
  · unfold shell coefficient
    rw [Nat.mul_zero,pow_zero,one_mul,neg_one_mul,neg_add,add_mul,exp_add,neg_one_mul]
    ring
  exact zero_mul _

theorem shell_readings [SFinite μ] (d : MassUV.Law F μ) (n : ℕ) (p : 0 < t) :
    mixed (shells μ) n t = ∫ m, m^(2*n) * kernel (1+t) m ∂μ := by
  rw [mixed,shells,integral_withDensity_eq_integral_toReal_smul
    (density_meas _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg _ _ _),smul_eq_mul,shifted]
  rw [integral_prod _ (density_finite d n (by positivity))]
  simp_rw [slice_integral]

def Data.pairs (D : Data X) := D.law.map fun z => (D.mass z,D.E z)

theorem Data.pairs_supported (D : Data X) : Supported D.pairs := by
  let := D.finite
  refine ⟨by unfold Data.pairs; infer_instance,?_⟩
  have c : MeasurableSet {y : ℝ × ℝ | 0 ≤ y.1 ∧ y.1 ≤ y.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  exact (ae_map_iff (D.mass_meas.prodMk D.energy).aemeasurable c).mpr
    (D.mass_le.mono fun _ h => ⟨sqrt_nonneg _,h⟩)

theorem pair_law [SFinite μ] (a : Reads D F) (d : MassUV.Law F μ) : D.pairs = shells μ := by
  apply unique D.pairs_supported (shells_supported d)
  intro n j
  have p : 0 < (j+1:ℝ) := by positivity
  rw [shell_readings d n p,← a.moments d n p,mixed,Data.pairs,
    integral_map (D.mass_meas.prodMk D.energy).aemeasurable (by unfold coefficient; fun_prop)]
  rfl

end
end Theory.JointShell
