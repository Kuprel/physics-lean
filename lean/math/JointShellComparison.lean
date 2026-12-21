import math.JointShellOptimization

/-!
# Conservation bounds the full trace contribution to the energy density

The scalar weight is uniform in the choice of a Borel set in joint mass
and energy. At zero invariant mass use the undivided inequality.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D B A : Data X} {L : ℝ}

open scoped ENNReal

def scalarWeight (y : ℝ × ℝ) := ENNReal.ofReal ((y.2^2-y.1^2)^2/(9*(y.1^2)^2))

theorem scalar_meas : Measurable scalarWeight := by unfold scalarWeight; fun_prop

theorem trace_base (D B : Data X) :
    (base D B).withDensity (D.pairs.rnDeriv (base D B)) = D.pairs := by
  let := D.pairs_supported.finite
  let := base_finite D B
  exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le
    (show D.pairs ≤ base D B from fun _ => le_self_add))

theorem energy_base (D B : Data X) :
    (base D B).withDensity (B.pairs.rnDeriv (base D B)) = B.pairs := by
  let := B.pairs_supported.finite
  let := base_finite D B
  exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le
    (show B.pairs ≤ base D B from fun _ => le_add_self))

theorem Conservation.lower (h : Conservation D B) :
    D.pairs.withDensity scalarWeight ≤ B.pairs := by
  have i : (D.pairs.rnDeriv (base D B)) * scalarWeight ≤ᵐ[base D B]
      (B.pairs.rnDeriv (base D B)) := by
    let := D.pairs_supported.finite
    let := B.pairs_supported.finite
    filter_upwards [h.local_bound,D.pairs.rnDeriv_lt_top (base D B),
      B.pairs.rnDeriv_lt_top (base D B)] with y a u v
    rw [Pi.mul_apply,scalarWeight,← ENNReal.toReal_le_toReal (by finiteness) v.ne,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    by_cases z : y.1 = 0
    · simp [z]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold tracePart energyPart at a
    linarith only [a]
  have q := withDensity_mono i
  rwa [withDensity_mul _ (Measure.measurable_rnDeriv _ _) scalar_meas,trace_base,energy_base] at q

theorem Conservation.null {V : Set (ℝ × ℝ)} (h : Conservation D B)
    (b : B.pairs V = 0) : D.pairs ({y | 0 ≤ y.1 ∧ y.1 < y.2} ∩ V) = 0 := by
  let := D.pairs_supported.finite
  rw [← trace_base D B,withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)]
  rw [← energy_base D B,withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)] at b
  refine measure_mono_null_ae ?_ b
  filter_upwards [h.local_bound,D.pairs.rnDeriv_lt_top (base D B)] with y a u
  rintro ⟨f,⟨p,q⟩,w⟩
  refine ⟨?_,w⟩
  intro e
  have k : 0 < tracePart D B y := ENNReal.toReal_pos f u.ne
  have j : 0 < y.2^2-y.1^2 := sub_pos.mpr (pow_lt_pow_left₀ q p (by decide : 2 ≠ 0))
  change B.pairs.rnDeriv (base D B) y = 0 at e
  simp only [energyPart,e,ENNReal.toReal_zero,mul_zero] at a
  exact (show 0 < (y.2^2-y.1^2)^2*tracePart D B y by positivity).not_ge a

end
end Theory.JointShell
