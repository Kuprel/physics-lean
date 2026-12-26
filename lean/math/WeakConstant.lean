import Mathlib
import math.Irreducible

/-!
# A locally integrable function with zero weak derivative is constant

On the line every smooth compactly supported test of integral zero is
the derivative of another such test. Subtracting a multiple of one
fixed bump gives the general case.
-/
namespace Theory.Line
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section

theorem compact_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hz : (∫ x, g x) = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ deriv G = g := by
  obtain ⟨a,ha⟩ := (show IsCompact (tsupport g) from hk).bddBelow
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport g) from hk).bddAbove
  let l := a-1
  let G (x : ℝ) := ∫ t in l..x, g t
  have hd (x : ℝ) : HasDerivAt G (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have ed : deriv G = g := funext fun x => (hd x).deriv
  have sm : ContDiff ℝ ∞ G :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,ed.symm ▸ hg⟩
  refine ⟨G,sm,HasCompactSupport.intro (show IsCompact (Icc l (max l b)) from isCompact_Icc) ?_,ed⟩
  intro x hx
  rcases lt_or_ge x l with h | h
  · unfold G
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h.le]
    have z : (∫ t in Ioc x l, g t) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro he
      have y := ha he
      have r := ht.2
      unfold l at r
      linarith
    rw [z,neg_zero]
  · unfold G
    rw [intervalIntegral.integral_of_le h,← hz]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro he
    have r := lt_of_not_ge (fun u => hx ⟨h,u⟩)
    exact ht ⟨lt_of_lt_of_le (sub_one_lt a) (ha he),
      (hb he).trans ((le_max_right l b).trans r.le)⟩

theorem constant_of_weak_zero {F : ℝ → ℂ} (hf : LocallyIntegrable F volume)
    (hz : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, deriv g x • F x) = 0) :
    ∃ c : ℂ, ∀ᵐ x, F x = c := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let w := b.normed volume
  have hw : ContDiff ℝ ∞ w := b.contDiff_normed
  have wk : HasCompactSupport w := b.hasCompactSupport_normed
  have iw : (∫ x, w x) = 1 := b.integral_normed
  let c := ∫ x, w x • F x
  refine ⟨c,ae_eq_of_integral_contDiff_smul_eq hf (locallyIntegrable_const _) ?_⟩
  intro g hg hk
  let t := ∫ x, g x
  have z : (∫ x, (g - t • w) x) = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply]
    have a : Integrable (fun x => t • w x) volume :=
      (hw.continuous.integrable_of_hasCompactSupport wk).smul t
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hk) a,integral_smul,iw,
      smul_eq_mul,mul_one]
    exact sub_self t
  obtain ⟨G,hG,kG,e⟩ := compact_primitive (hg.sub (contDiff_const.smul hw))
    (hk.sub (wk.smul_left)) z
  change deriv G = g - t • w at e
  have eq := hz G hG kG
  rw [e] at eq
  simp only [Pi.sub_apply,Pi.smul_apply,sub_smul,smul_assoc] at eq
  have a : Integrable (fun x => t • (w x • F x)) volume :=
    (hf.integrable_smul_left_of_hasCompactSupport hw.continuous wk).smul t
  rw [integral_sub (hf.integrable_smul_left_of_hasCompactSupport hg.continuous hk) a,
    integral_smul,sub_eq_zero] at eq
  rw [integral_smul_const]
  exact eq

theorem compact_derivative {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    (∫ x, deriv F x) = 0 := by
  have h := hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hd : Integrable (deriv F) volume := (hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hk.deriv
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hd,compl_Iic,
    hk.integral_Iic_deriv_eq h,hk.integral_Ioi_deriv_eq h,add_neg_cancel]

end
end Theory.Line
