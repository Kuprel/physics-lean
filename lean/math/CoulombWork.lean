import math.CoulombProfiles

/-! # The integrated electric force is the negative displacement derivative -/
namespace Theory.CoulombProfiles
open MeasureTheory Filter Topology Real Metric QEDCoulomb ConcentratingPairs
open InnerProductSpace
noncomputable section

def displaced (ε : ℝ) (f g : Cloud) (z : Space) :=
  pair volume f g (fun r => potential 1 1 ε (z + r))

variable {u v : ℕ → Cloud} {a b : Space} {p q : ℝ}

/-- For sufficiently separated clouds the derivative can be taken inside
the integral. The bound is uniform in translations near zero. -/
theorem work (hu : Cluster volume u a p) (hv : Cluster volume v b q)
    (fu : ∀ n, Regular (u n)) (fv : ∀ n, Regular (v n)) (hab : a ≠ b) (ε : ℝ) :
    ∀ᶠ n in atTop, HasGradientAt (displaced ε (u n) (v n)) (-force ε (u n) (v n)) 0 := by
  let C := ‖field ε (a-b)‖ + 1
  have hz := sub_ne_zero.mpr hab
  have hd : ∀ᶠ y in 𝓝 (a-b), y ≠ 0 ∧ ‖field ε y‖ < C :=
    (eventually_ne_nhds hz).and ((field_cont ε hz).norm.eventually
      (gt_mem_nhds (by unfold C; linarith)))
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [hu.near hv (ball_mem_nhds (a-b) (show 0 < δ/2 by positivity))] with n hn
  let W := weight (u n) (v n)
  have hw : Measurable W := ((hu.measurable n).comp measurable_fst).mul
    ((hv.measurable n).comp measurable_snd)
  have hi : Integrable W (volume.prod volume) := weight_int hu hv n
  have region (w : Two) (hw' : W w ≠ 0) (z : Space) (h : z ∈ ball (0:Space) (δ/2)) :
      z + (w.1-w.2) ≠ 0 ∧ ‖field ε (z + (w.1-w.2))‖ < C := by
    apply H
    have ht := dist_add_add_le z (w.1-w.2) 0 (a-b)
    rw [zero_add] at ht
    linarith [mem_ball.mp h, mem_ball.mp (hn w hw')]
  let F := fun z : Space => fun w : Two => W w • potential 1 1 ε (z + (w.1-w.2))
  let D := fun z : Space => fun w : Two =>
    toDual ℝ Space (-(W w • field ε (z + (w.1-w.2))))
  have hgrad : HasFDerivAt (fun z => ∫ w, F z w ∂volume.prod volume)
      (∫ w, D 0 w ∂volume.prod volume) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := D) (ball_mem_nhds 0 (show 0 < δ/2 by positivity)) ?_ ?_ ?_ ?_
      (hi.norm.mul_const C) ?_
    · exact Eventually.of_forall fun _ => by unfold F potential; fun_prop
    · simp only [F,zero_add,W]
      exact integrable (fu n) (fv n) ε
    · unfold D field
      fun_prop
    · filter_upwards with w z h
      simp only [D,LinearIsometryEquiv.norm_map,norm_neg,norm_smul]
      by_cases hw' : W w = 0
      · simp [hw']
      exact mul_le_mul_of_nonneg_left (region w hw' z h).2.le (norm_nonneg _)
    · filter_upwards with w z h
      by_cases hw' : W w = 0
      · simp [F,D,hw',hasFDerivAt_const]
      have h₁ : HasGradientAt (potential 1 1 ε) (-field ε (z + (w.1-w.2)))
          (z + (w.1-w.2)) := by
        simpa only [field, neg_div, neg_smul, one_mul] using
          potential_gradient 1 1 ε _ (region w hw' z h).1
      have h₂ := (h₁.hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (w.1-w.2))).const_smul (W w)
      simp [D,F]
      simp [Function.comp_def] at h₂
      exact h₂
  rw [hasGradientAt_iff_hasFDerivAt]
  apply hgrad.congr_fderiv
  simp only [D, zero_add, ← integral_neg, force, pair, W]
  exact (toDual ℝ Space).toLinearIsometry.integral_comp_comm _

/-- Charges of either sign may be used, with arbitrary changes of profile.
Both observables are obtained from the same pair interaction. -/
theorem one_sign (hu : Cluster volume u a p) (hv : Cluster volume v b q)
    (su : ∀ n, (∀ x, 0 ≤ u n x) ∨ (∀ x, u n x ≤ 0))
    (sv : ∀ n, (∀ x, 0 ≤ v n x) ∨ (∀ x, v n x ≤ 0))
    (fu : ∀ n, Regular (u n)) (fv : ∀ n, Regular (v n)) (hab : a ≠ b) (ε : ℝ) :
    Tendsto (fun n => interaction ε (u n) (v n)) atTop (𝓝 (potential p q ε (a-b))) ∧
    Tendsto (fun n => -gradient (displaced ε (u n) (v n)) 0) atTop
      (𝓝 ((p*q / (4*π*ε*‖a-b‖^2)) • (‖a-b‖⁻¹ • (a-b)))) := by
  obtain ⟨he,hf⟩ := convergence hu hv (hu.controlled su) (hv.controlled sv) fu fv hab ε
  rw [coulomb_force _ _ _ _ (sub_ne_zero.mpr hab)] at hf
  refine ⟨he, hf.congr' ?_⟩
  filter_upwards [work hu hv fu fv hab ε] with n hn
  rw [hn.gradient, neg_neg]

end
end Theory.CoulombProfiles
