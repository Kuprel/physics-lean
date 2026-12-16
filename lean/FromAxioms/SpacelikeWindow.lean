import FromAxioms.SpacelikeSmearing

/-!
# A nonzero spacelike test with bounds of every order

Use a smooth pulse in time at fixed spatial separation. The time support
lies strictly inside the spacelike region. Integration by parts moves
each derivative from the observed function to the pulse.
-/
namespace FromAxioms.SpacelikeWindow
open MeasureTheory Filter Topology Metric SpacelikeSmearing SpectralBoost
open scoped ContDiff
noncomputable section

def bump : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def line (t : ℝ) : Mom := (2+t,2-t)

theorem location {t : ℝ} (ht : t ∈ closedBall (0:ℝ) 1) : box (line t) := by
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le] at ht
  simp only [line,box]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem parts (d : ℕ) (u : ℝ → ℂ) (h : ContDiff ℝ ∞ u)
    (s : tsupport u ⊆ closedBall (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g →
      (∀ t ∈ closedBall (0:ℝ) 1, ‖g t‖ ≤ 1) →
      ‖∫ t, u t * iteratedDeriv d g t‖ ≤ C := by
  have hk : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport u).trans s)
  induction d generalizing u with
  | zero =>
    have hi := h.continuous.integrable_of_hasCompactSupport (μ := volume) hk
    refine ⟨∫ t, ‖u t‖,integral_nonneg (fun t => norm_nonneg (u t)),fun g hg hb => ?_⟩
    simp only [iteratedDeriv_zero]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono ((h.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hk.mul_right).norm hi.norm
    intro t
    by_cases hz : u t = 0
    · simp [hz]
    change ‖u t * g t‖ ≤ ‖u t‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ (s (subset_tsupport u hz)))
  | succ d ih =>
    have du := (contDiff_infty_iff_deriv.mp h).2
    obtain ⟨C,hc,b⟩ := ih (deriv u) du (tsupport_deriv_subset.trans s) hk.deriv
    refine ⟨C,hc,fun g hg hb => ?_⟩
    have cg := hg.continuous_iteratedDeriv d (WithTop.coe_le_coe.mpr le_top)
    have cd := hg.continuous_iteratedDeriv (d+1) (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedDeriv_succ] at cd ⊢
    have e := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (h.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hg.differentiable_iteratedDeriv d (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top d)) x).hasDerivAt)
      ((h.continuous.mul cd).integrable_of_hasCompactSupport hk.mul_right)
      ((du.continuous.mul cg).integrable_of_hasCompactSupport hk.deriv.mul_right)
      ((h.continuous.mul cg).integrable_of_hasCompactSupport hk.mul_right)
    rw [e,norm_neg]
    exact b g hg hb

def pulse : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (bump t)

instance finite : IsFiniteMeasure pulse :=
  isFiniteMeasure_withDensity_ofReal
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport).hasFiniteIntegral

theorem nonzero : pulse ≠ 0 := by
  intro hz
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) hz
  simp only [pulse,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  have hp : 0 < ∫⁻ t, ENNReal.ofReal (bump t) := by
    rw [lintegral_pos_iff_support bump.continuous.measurable.ennreal_ofReal]
    have hs : Function.support (fun t => ENNReal.ofReal (bump t)) = Function.support ⇑bump := by
      ext t
      simp only [Function.mem_support,ENNReal.ofReal_ne_zero_iff]
      exact (lt_iff_le_and_ne.trans (and_iff_right bump.nonneg)).trans ne_comm
    rw [hs,bump.support_eq]
    exact isOpen_ball.measure_pos _ ⟨0,mem_ball_self (show 0 < bump.rOut by norm_num [bump])⟩
  exact hp.ne' he

theorem inside : ∀ᵐ x ∂pulse.map line, box x := by
  have m : Measurable line := by unfold line; fun_prop
  rw [ae_map_iff m.aemeasurable (by unfold box; measurability),pulse,ae_withDensity_iff bump.continuous.measurable.ennreal_ofReal]
  filter_upwards with t ht
  apply location
  have hs : t ∈ tsupport ⇑bump := subset_tsupport _ (show bump t ≠ 0 by
    intro he
    simp [he] at ht)
  rw [bump.tsupport_eq] at hs
  exact hs

theorem regular : smooth (pulse.map line) := by
  intro d
  have hu : ContDiff ℝ ∞ (fun t => (bump t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hs : tsupport (fun t => (bump t : ℂ)) ⊆ closedBall (0:ℝ) 1 := by
    have hi : Function.support (fun t => (bump t : ℂ)) ⊆ Function.support ⇑bump := by
      intro x hx
      simpa [Function.mem_support] using hx
    have hm := closure_mono hi
    change _ ⊆ tsupport ⇑bump at hm
    rw [bump.tsupport_eq] at hm
    exact hm
  obtain ⟨C,hc,h⟩ := parts d _ hu hs
  refine ⟨C,hc,fun f hf hb => ?_⟩
  let r := fun x : Mom => iteratedDeriv d (fun y : ℝ => f (x.1+y,x.2-y)) 0
  change ‖∫ x, r x ∂pulse.map line‖ ≤ C
  by_cases hm : AEStronglyMeasurable r (pulse.map line)
  · rw [integral_map (show Measurable line by unfold line; fun_prop).aemeasurable hm,pulse,
      integral_withDensity_eq_integral_toReal_smul bump.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have eq (t : ℝ) : r (line t) = iteratedDeriv d (f ∘ line) t := by
      have e : (fun y : ℝ => f ((line t).1+y,(line t).2-y)) =
          fun y : ℝ => (f ∘ line) (t+y) := by
        funext y
        simp [line,add_assoc,sub_sub]
      unfold r
      simp only [e,iteratedDeriv_comp_const_add,add_zero]
    simp only [eq,ENNReal.toReal_ofReal bump.nonneg,Complex.real_smul]
    exact h _ (hf.comp (by unfold line; fun_prop)) (fun t ht => hb _ (location ht))
  · rw [integral_undef (fun hi => hm hi.aestronglyMeasurable),norm_zero]
    exact hc

def test : Test where
  σ := pulse.map line
  nonzero := fun h => nonzero ((Measure.map_eq_zero_iff
    (show Measurable line by unfold line; fun_prop).aemeasurable).mp h)
  inside := inside
  regular := regular

theorem continuous (J : Test) : Continuous (transform J 1 0) := by
  apply continuous_of_dominated (F := wave 1 0) (bound := fun _ => 1)
    (fun p => (show Continuous (wave 1 0 p) by unfold wave; fun_prop).aestronglyMeasurable)
    _ (integrable_const _)
  · exact Eventually.of_forall fun x => by unfold wave; fun_prop
  · intro p
    exact Eventually.of_forall fun x => by simp [wave,Complex.norm_exp]

theorem at_zero (J : Test) : transform J 1 0 0 = (J.σ.real Set.univ : ℂ) := by
  simp [transform,wave,integral_const,Complex.real_smul]

theorem positive (J : Test) : 0 < J.σ.real Set.univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr J.nonzero) (measure_ne_top _ _)

end
end FromAxioms.SpacelikeWindow
