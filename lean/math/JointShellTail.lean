import math.JointShellScalar

/-!
# Large-time bounds on the positive scalar contribution

Subtracting any later time incurs a nonnegative difference. The
scalar contribution has zero plateau even when its support reaches zero.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {μ : Measure ℝ} {F : ℝ → ℝ} {Q : Measure (ℝ × ℝ)}
  {t r x : ℝ} {f : ℝ × ℝ → ℝ}

def energyValue (Q : Measure (ℝ × ℝ)) (t : ℝ) := ∫ y, damp t y ∂Q

theorem Supported.damp_bound (a : Supported Q) (j : 0 ≤ t) :
    ∀ᵐ y ∂Q, ‖damp t y‖ ≤ 1 := by
  filter_upwards [a.cone] with y v
  rw [damp,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr j) (v.1.trans v.2)

theorem Supported.damp_finite (a : Supported Q) (j : 0 ≤ t) : Integrable (damp t) Q := by
  let := a.finite
  exact Integrable.of_bound (by unfold damp; fun_prop) 1 (a.damp_bound j)

theorem energy_drop {R : Measure (ℝ × ℝ)} (a : Supported Q) (v : R ≤ Q)
    (j : 0 ≤ t) (z : t ≤ r) :
    energyValue R t - energyValue R r ≤ energyValue Q t - energyValue Q r := by
  have p := a.damp_finite j
  have q := a.damp_finite (j.trans z)
  unfold energyValue
  rw [← integral_sub (p.mono_measure v) (q.mono_measure v),← integral_sub p q]
  refine integral_mono_measure v ?_ (p.sub q)
  filter_upwards [a.cone] with y e
  exact sub_nonneg.mpr (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg z) (e.1.trans e.2)))

theorem scalar_limit (p : MassUV.Law F μ) (a : Supported Q) (v : scalar μ ≤ Q) :
    Tendsto (energyValue (scalar μ)) atTop (𝓝 0) := by
  let := a.finite
  let : IsFiniteMeasure (scalar μ) := isFiniteMeasure_of_le Q v
  have b : ∀ᵐ y ∂scalar μ, 0 < y.2 := (withDensity_absolutelyContinuous _ _).ae_le
    ((shell_strict p).mono fun _ q => q.1.trans_lt q.2)
  have z : ∀ᵐ y ∂scalar μ, Tendsto (fun r => damp r y) atTop (𝓝 0) := by
    filter_upwards [b] with y j
    refine (Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr j))).congr ?_
    intro r
    simp [damp]
  have i : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (damp t) (scalar μ) :=
    Eventually.of_forall fun _ => by unfold damp; fun_prop
  have k := tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) i
    ((eventually_ge_atTop 0).mono fun _ q => ae_mono v (a.damp_bound q)) (integrable_const _) z
  rw [integral_zero] at k
  exact k

theorem scalar_integral [SFinite μ] (p : MassUV.Law F μ) (a : Supported Q)
    (v : scalar μ ≤ Q) (j : 0 ≤ r) :
    Integrable (fun x => RadialShell.kernel 2 (1+r) x / (9*x^4)) μ ∧
    energyValue (scalar μ) r = ∫ x, RadialShell.kernel 2 (1+r) x / (9*x^4) ∂μ :=
  scalar_reading p ((a.damp_finite j).mono_measure v)

theorem scalar_atom [SFinite μ] (p : MassUV.Law F μ) (a : Supported Q)
    (v : scalar μ ≤ Q) (j : 0 ≤ r) (x : ℝ) :
    μ.real {x} * (RadialShell.kernel 2 (1+r) x / (9*x^4)) ≤ energyValue (scalar μ) r := by
  obtain ⟨i,e⟩ := scalar_integral p a v j
  rw [e,← smul_eq_mul,← integral_singleton (f := fun y => RadialShell.kernel 2 (1+r) y / (9*y^4))]
  exact setIntegral_le_integral i (ae_of_all _ fun y =>
    div_nonneg (RadialShell.kernel_nonneg _ _ _) (by positivity))

end
end Theory.JointShell
