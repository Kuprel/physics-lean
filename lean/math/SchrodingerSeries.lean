import math.DysonTerms

/-!
# A vector Dyson series for strongly continuous operators

Continuity on each individual vector is enough. Uniform boundedness on
compact intervals supplies the estimate for the integrals. This matters
for an interaction conjugated by a strongly continuous unitary group,
whose operator norm need not vary continuously.
-/
namespace Theory.SchrodingerMath.Series
noncomputable section
open Set Filter Topology intervalIntegral Dyson
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {L : ℝ → E →L[ℂ] E}

def Regular (L : ℝ → E →L[ℂ] E) := ∀ x, Continuous (fun t => L t x)

/-- Uniform boundedness upgrades pointwise compact bounds to one norm bound. -/
theorem Regular.bounded (h : Regular L) {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ‖L u‖ ≤ C := by
  obtain ⟨C,hc⟩ := banach_steinhaus (g := fun u : K => L u) (by
    intro x
    obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn (h x).continuousOn
    exact ⟨B,fun u => hb u u.property⟩)
  exact ⟨|C|,abs_nonneg _,fun u hu => (hc ⟨u,hu⟩).trans (le_abs_self _)⟩

/-- The input may vary together with the operator. -/
theorem Regular.apply (h : Regular L) {ψ : ℝ → E} (hp : Continuous ψ) :
    Continuous (fun t => L t (ψ t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨C,_,hc⟩ := h.bounded (isCompact_Icc (a := t-1) (b := t+1))
  have hu : Tendsto (fun s => L s (ψ s - ψ t)) (𝓝 t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun s => C * ‖ψ s - ψ t‖) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hp.tendsto t)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)]
      with s hs
    exact ((L s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hc s hs) (norm_nonneg _))
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add] using hu.add ((h (ψ t)).tendsto t)

def term (L : ℝ → E →L[ℂ] E) (a : ℝ) (x : E) : ℕ → ℝ → E
  | 0 => fun _ => x
  | n+1 => fun t => ∫ u in a..t, L u (term L a x n u)

variable (a : ℝ) (x : E)

theorem term_cont (h : Regular L) (n : ℕ) : Continuous (term L a x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := h.apply ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (integral_hasDerivAt_right (hc.intervalIntegrable a t)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

theorem term_rate (h : Regular L) (n : ℕ) (t : ℝ) :
    HasDerivAt (term L a x (n+1)) (L t (term L a x n t)) t := by
  have hc := h.apply (term_cont a x h n)
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem measure (C : ℝ) (hc : 0 ≤ C) (n : ℕ) (t : ℝ) :
    |∫ u in a..t, C * (|(u-a)*C|^n / n.factorial) * ‖x‖| =
      |(t-a)*C|^(n+1) / (n+1).factorial * ‖x‖ := by
  rw [intervalIntegral.integral_mul_const,abs_mul,abs_norm]
  have m := integrate_bound a (L := fun _ => C) continuous_const n t
  simp only [mass,Real.norm_eq_abs,abs_of_nonneg hc,intervalIntegral.integral_const,
    smul_eq_mul] at m
  exact congrArg (· * ‖x‖) m

omit [CompleteSpace E] in
/-- The estimate uses only the norm bound on the segment of integration. -/
theorem estimate (n : ℕ) (t : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ u ∈ uIcc a t, ‖L u‖ ≤ C) :
    ‖term L a x n t‖ ≤ |(t-a)*C|^n / n.factorial * ‖x‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    simp only [term]
    rw [← measure a x C hc]
    have hb (u : ℝ) (hu : u ∈ uIcc a t) : ‖L u (term L a x n u)‖ ≤
        C * (|(u-a)*C|^n / n.factorial) * ‖x‖ := by
      rw [mul_assoc]
      exact ((L u).le_opNorm _).trans
        (mul_le_mul (bound u hu) (ih u (fun v hv => bound v (uIcc_subset_uIcc_left hu hv)))
          (norm_nonneg _) hc)
    have cont : Continuous (fun u => C * (|(u-a)*C|^n / n.factorial) * ‖x‖) := by fun_prop
    rcases le_total a t with ht|ht
    · exact (norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun u hu => hb u (Icc_subset_uIcc (Ioc_subset_Icc_self hu)))
        (cont.intervalIntegrable _ _)).trans (le_abs_self _)
    · rw [integral_symm (f := fun u => L u (term L a x n u)),
        integral_symm (f := fun u => C * _ * ‖x‖),norm_neg,abs_neg]
      exact (norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun u hu => hb u (by rw [uIcc_comm]; exact Icc_subset_uIcc (Ioc_subset_Icc_self hu)))
        (cont.intervalIntegrable _ _)).trans (le_abs_self _)

def solution (L : ℝ → E →L[ℂ] E) (a : ℝ) (x : E) (t : ℝ) := ∑' n, term L a x n t

theorem summable (h : Regular L) (t : ℝ) : Summable (fun n => term L a x n t) := by
  obtain ⟨C,hc,b⟩ := h.bounded (isCompact_uIcc (a := a) (b := t))
  exact ((Real.summable_pow_div_factorial _).mul_right ‖x‖).of_norm_bounded
    (fun n => estimate a x n t hc b)

theorem initial (h : Regular L) : solution L a x a = x := by
  rw [solution,(summable a x h a).tsum_eq_zero_add]
  simp [term]

theorem rate (h : Regular L) (t : ℝ) :
    HasDerivAt (solution L a x) (L t (solution L a x t)) t := by
  let J := Ioo (t-1) (t+1)
  have ht : t ∈ J := ⟨by linarith,by linarith⟩
  let K := Icc (min a (t-1)) (max a (t+1))
  have ha : a ∈ K := ⟨min_le_left _ _,le_max_left _ _⟩
  obtain ⟨C,hc,b⟩ := h.bounded (show IsCompact K from isCompact_Icc)
  obtain ⟨D,d⟩ := (isCompact_Icc (a := t-1) (b := t+1)).exists_bound_of_continuousOn
    (show Continuous (fun s : ℝ => (s-a)*C) by fun_prop).continuousOn
  have hd (n : ℕ) (s : ℝ) (hs : s ∈ J) :
      ‖L s (term L a x n s)‖ ≤ C * (D^n / n.factorial * ‖x‖) := by
    have hs' : s ∈ K := ⟨(min_le_right _ _).trans hs.1.le,hs.2.le.trans (le_max_right _ _)⟩
    apply ((L s).le_opNorm _).trans
    refine mul_le_mul (b s hs') ((estimate a x n s hc
      (fun u hu => b u (uIcc_subset_Icc ha hs' hu))).trans ?_) (norm_nonneg _) hc
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (d s (Ioo_subset_Icc_self hs)) n) (by positivity)) (norm_nonneg _)
  have he := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => term L a x (n+1)) (g' := fun n s => L s (term L a x n s))
    (((Real.summable_pow_div_factorial D).mul_right ‖x‖).mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => term_rate a x h n s) hd ht ((summable_nat_add_iff 1).mpr (summable a x h t)) ht
  rw [← (L t).map_tsum (summable a x h t)] at he
  apply (he.const_add x).congr_of_eventuallyEq
  filter_upwards with s
  exact (summable a x h s).tsum_eq_zero_add

end
end Theory.SchrodingerMath.Series
