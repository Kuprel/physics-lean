import math.MaxwellStationary

/-!
# Gauge invariance of the full action is current conservation

An exact perturbation leaves the kinetic term fixed. For every compact
gauge function the entire action change is its pairing with the divergence
of the source, multiplied by the gauge parameter. This holds at all
backgrounds, including those that are not critical points.
-/

namespace Theory.Electrodynamics.Action
noncomputable section
open MaxwellPotential Retarded MeasureTheory
open scoped ContDiff

def GaugeInvariant (J A : Covector) : Prop :=
  ∀ χ : Scalar, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∀ t : ℝ, change J A (fderiv ℝ χ) t = 0

variable {A J : Covector} {χ : Scalar}

theorem exact_kinetic (A : Covector) (h : ContDiff ℝ ∞ χ) (x : Event) :
    kinetic A (fderiv ℝ χ) x = 0 := by
  rw [symmetric]
  simp [kinetic,field,gradient_curl h]

theorem test_divergence (hj : ContDiff ℝ ∞ J) (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    (∫ x, -coupling J (fderiv ℝ χ) x) = ∫ x, χ x * divergence J x := by
  let D := fun u => dir u (χ * component J u)
  have : Measure.IsAddHaarMeasure (volume : Measure Event) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
    infer_instance
  have di (u) : Integrable (D u) ∧ (∫ x, D u x) = 0 := by
    refine compact_boundary volume ((h.mul (smooth_component hj u)).of_le (by simp)) ?_ u
    exact HasCompactSupport.intro hc fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have p (x) : -coupling J (fderiv ℝ χ) x = χ x * divergence J x - traceM D x := by
    have e (u) := dir_product h (smooth_component hj u) u x
    simp only [coupling,divergence,traceM,Fin.sum_univ_four,Pi.sub_apply,D,
      e,show sign 0 = 1 from rfl,
      show sign 1 = -1 from rfl,show sign 2 = -1 from rfl,show sign 3 = -1 from rfl,
      show base 0 = T from rfl,show base 1 = X from rfl,show base 2 = Y from rfl,
      show base 3 = Z from rfl]
    simp only [component,dir]
    ring
  have hi : Integrable (fun x => χ x * divergence J x) :=
    (h.continuous.mul (divergence_smooth hj).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have dx : Integrable (fun x => D T x - D X x) := (di T).1.sub (di X).1
  have dy : Integrable (fun x => D T x - D X x - D Y x) := dx.sub (di Y).1
  have dz : Integrable (traceM D) := dy.sub (di Z).1
  simp_rw [p]
  rw [integral_sub hi dz]
  simp only [traceM,Pi.sub_apply]
  rw [integral_sub dy (di Z).1,
    integral_sub dx (di Y).1,integral_sub (di T).1 (di X).1]
  simp only [fun u => (di u).2,sub_zero]

theorem gauge_change (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A)
    (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (t : ℝ) :
    change J A (fderiv ℝ χ) t = t * ∫ x, χ x * divergence J x := by
  unfold change
  simp_rw [increment _ ha (gradient_smooth h),variation,exact_kinetic _ h,
    neg_zero,zero_sub,mul_zero,add_zero]
  rw [integral_const_mul,test_divergence hj h hc]

theorem gauge_conservation (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) :
    GaugeInvariant J A ↔ divergence J = 0 := by
  constructor
  · intro h
    have c := (divergence_smooth hj).continuous
    apply (Continuous.ae_eq_iff_eq volume c continuous_const).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
    intro χ hχ hc
    simpa only [gauge_change hj ha hχ hc,one_mul,smul_eq_mul] using h χ hχ hc 1
  · intro hc χ hχ hk t
    rw [gauge_change hj ha hχ hk]
    simp [hc]

theorem gauge_iff_stationary_exists (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) :
    GaugeInvariant J A ↔ ∃ B, ContDiff ℝ ∞ B ∧ Stationary J B :=
  (gauge_conservation hj ha).trans (stationary_exists hj).symm

end
end Theory.Electrodynamics.Action
