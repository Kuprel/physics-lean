import math.MaxwellDensity
import math.CompactDerivative

/-!
# Compact perturbations of the Maxwell action

Taking the difference before integration makes the action change
well-defined even for an unbounded background. A product rule in
each pair of directions retains all boundary derivatives.
-/

namespace Theory.Electrodynamics.Action
noncomputable section
open MaxwellPotential Retarded Poynting MeasureTheory
open scoped ContDiff

variable {J A H : Covector}

def defect (J A : Covector) (v : Event) :=
  traceM (fun u => dir u (strength A u v)) - component J v

def bulk (J A H : Covector) (x : Event) :=
  ∑ k, sign k * defect J A (base k) x * H x (base k)

def boundary (A H : Covector) (i k : Fin 4) :=
  field A i k * component H (base k)

theorem kinetic_integrable (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) : Integrable (kinetic A H) := by
  have h (i k) : Continuous (derivativeSlot H i k) :=
    (smooth_dir _ (smooth_component hh _)).continuous
  have d (i k) : Continuous (field A i k) := (smooth_strength ha _ _).continuous
  have c : Continuous (kinetic A H) := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun i _ => (continuous_const.mul (d i k)).mul (h i k)
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc
  intro x hx
  have z (i k) : derivativeSlot H i k x = 0 := by
    have ht : x ∉ tsupport (component H (base k)) := by
      refine fun h => hx ((show tsupport (component H (base k)) ⊆ tsupport H from ?_) h)
      refine closure_minimal ?_ (isClosed_tsupport H)
      intro y hy
      exact subset_tsupport H (show H y ≠ 0 from fun h => hy (by simp [component,h]))
    rw [derivativeSlot,dir,fderiv_of_notMem_tsupport ℝ ht]
    rfl
  simp [kinetic,z]

theorem coupling_integrable (hj : ContDiff ℝ ∞ J) (hh : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) : Integrable (coupling J H) := by
  have c : Continuous (coupling J H) := continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (smooth_component hj (base k)).continuous).mul
      (smooth_component hh (base k)).continuous
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
    simp [coupling,image_eq_zero_of_notMem_tsupport hx])

theorem first_variation (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) :
    HasDerivAt (change J A H) (∫ x, variation J A H x) 0 := by
  have vi : Integrable (variation J A H) :=
    (kinetic_integrable ha hh hc).neg.sub (coupling_integrable hj hh hc)
  have ki := kinetic_integrable hh hh hc
  have p : change J A H = fun t => t * (∫ x, variation J A H x) +
      (-(t^2)/2) * (∫ x, kinetic H H x) := by
    funext t
    unfold change
    simp_rw [increment J ha hh]
    rw [integral_add (vi.const_mul t) (ki.const_mul _),integral_const_mul,integral_const_mul]
  rw [p]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (∫ x, variation J A H x)).add
    ((((hasDerivAt_id' (0:ℝ)).pow 2).neg.div_const 2).mul_const (∫ x, kinetic H H x))

theorem local_identity (J : Covector) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (x) : variation J A H x = bulk J A H x -
      ∑ k, ∑ i, sign k * sign i * dir (base i) (boundary A H i k) x := by
  have d i k : dir (base i) (boundary A H i k) x =
      dir (base i) (field A i k) x * H x (base k) + field A i k x * derivativeSlot H i k x :=
    dir_product (smooth_strength ha _ _) (smooth_component hh _) _ _
  rw [variation,kinetic,coupling,bulk,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [d,defect,field,component,traceM,Fin.sum_univ_four,Pi.sub_apply,
    show sign 0 = 1 from rfl,show sign 1 = -1 from rfl,show sign 2 = -1 from rfl,
    show sign 3 = -1 from rfl,show base 0 = T from rfl,show base 1 = X from rfl,
    show base 2 = Y from rfl,show base 3 = Z from rfl]
  ring

theorem boundary_integral (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) (i k : Fin 4) :
    Integrable (dir (base i) (boundary A H i k)) ∧
      (∫ x, dir (base i) (boundary A H i k) x) = 0 := by
  have h : ContDiff ℝ ∞ (boundary A H i k) :=
    (smooth_strength ha _ _).mul (smooth_component hh _)
  have : Measure.IsAddHaarMeasure (volume : Measure Event) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
    infer_instance
  refine compact_boundary volume (h.of_le (by simp)) ?_ (base i)
  exact HasCompactSupport.intro hc fun x hx => by
    simp [boundary,component,image_eq_zero_of_notMem_tsupport hx]

end
end Theory.Electrodynamics.Action
