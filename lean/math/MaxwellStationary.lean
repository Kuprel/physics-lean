import math.MaxwellVariation

/-!
# Maxwell's equations from the integrated action

Stationarity is tested against all smooth compactly supported
covector fields. The fundamental lemma detects every component of
the residual, including the Gauss constraint. No gauge is imposed.
-/

namespace Theory.Electrodynamics.Action
noncomputable section
open MaxwellPotential Retarded Poynting MeasureTheory
open scoped ContDiff

def Stationary (J A : Covector) : Prop :=
  ∀ H : Covector, ContDiff ℝ ∞ H → HasCompactSupport H → HasDerivAt (change J A H) 0 0

variable {J A H : Covector}

theorem defect_smooth (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) (v) :
    ContDiff ℝ ∞ (defect J A v) := by
  have h u := smooth_dir u (smooth_strength ha u v)
  exact ((((h T).sub (h X)).sub (h Y)).sub (h Z)).sub (smooth_component hj v)

theorem by_parts (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) (hh : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) :
    HasDerivAt (change J A H) (∫ x, bulk J A H x) 0 := by
  have hi (i k : Fin 4) := boundary_integral ha hh hc i k
  have d (k i : Fin 4) := (hi i k).1.const_mul (sign k * sign i)
  have h : Integrable (bulk J A H) := by
    have ht : Continuous (bulk J A H) := continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (defect_smooth hj ha (base k)).continuous).mul
        (smooth_component hh (base k)).continuous
    exact ht.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
      simp [bulk,image_eq_zero_of_notMem_tsupport hx])
  have ht := first_variation hj ha hh hc
  simp_rw [local_identity J ha hh] at ht
  rw [integral_sub h (integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun i _ => d k i),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun i _ => d k i)] at ht
  have z (k) : (∫ x, ∑ i, sign k * sign i * dir (base i) (boundary A H i k) x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => d k i)]
    simp only [integral_const_mul,fun i => (hi i k).2,mul_zero,Finset.sum_const_zero]
  simpa only [z,Finset.sum_const_zero,sub_zero] using ht

theorem test_component (J A : Covector) (i : Fin 4) (g : Scalar) (x) :
    bulk J A (fun y => g y • Electrodynamics.coord i) x =
      g x • (sign i * defect J A (base i) x) := by
  simp [bulk,smul_apply,dual,mul_ite,mul_comm (g x)]

theorem Stationary.detect (hs : Stationary J A) (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A)
    (i : Fin 4) : defect J A (base i) = 0 := by
  let f := fun x => sign i * defect J A (base i) x
  have c : Continuous f := continuous_const.mul (defect_smooth hj ha _).continuous
  have z : f = 0 := by
    apply (Continuous.ae_eq_iff_eq volume c continuous_const).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
    intro g hg hc
    let H : Covector := fun y => g y • Electrodynamics.coord i
    have hh : ContDiff ℝ ∞ H := smooth_scale hg (Electrodynamics.coord i)
    have hk : HasCompactSupport H := hc.smul_right (f' := fun _ => Electrodynamics.coord i)
    have h := (by_parts hj ha hh hk).unique (hs H hh hk)
    simp_rw [H,test_component] at h
    exact h
  funext x
  exact (mul_eq_zero.mp (congrFun z x)).resolve_left (by unfold sign; split <;> norm_num)

theorem stationary_iff (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) :
    Stationary J A ↔ Retarded.Maxwell A J := by
  constructor
  · intro hs v
    apply sub_eq_zero.mp
    change defect J A v = 0
    funext x
    have hf : ContDiff ℝ ∞ (form (readings A).1 (readings A).2) :=
      form_smooth (fun _ => smooth_strength ha _ _) (fun _ => smooth_strength ha _ _)
    exact base_zero (fun u => defect J A u x)
      (by intros; simp [defect,traceM,component,← readings_form ha,entry_dir hf]; ring)
      (by intros; simp [defect,traceM,component,← readings_form ha,entry_dir hf,mul_sub])
      (fun i => congrFun (hs.detect hj ha i) x) v
  · intro hm H hh hc
    have h (v) : defect J A v = 0 := sub_eq_zero.mpr (hm v)
    simpa [bulk,h] using by_parts hj ha hh hc

theorem stationary_exists (hj : ContDiff ℝ ∞ J) :
    (∃ A, ContDiff ℝ ∞ A ∧ Stationary J A) ↔ divergence J = 0 := by
  constructor
  · rintro ⟨A,ha,h⟩
    exact (potential_laws ha ((stationary_iff hj ha).mp h)).conserved
  · intro h
    obtain ⟨A,ha,_,hm⟩ := (lorenz_iff hj).mpr h
    exact ⟨A,ha,(stationary_iff hj ha).mpr hm⟩

end
end Theory.Electrodynamics.Action
