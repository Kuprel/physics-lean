import Mathlib
import math.Irreducible

/-!
# Continuous semigroups in a unital Banach algebra

Recover a generator using the primitive near zero. A local inverse of
exp gives a product formula for every differentiable comparison curve
through the identity, without a commutativity hypothesis.
-/
namespace Theory.Dynamics
noncomputable section
open MeasureTheory Filter Topology Set NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem logarithm : ∃ l : A → A, l 1 = 0 ∧
    HasFDerivAt l (ContinuousLinearMap.id ℝ A) 1 ∧
    ∀ᶠ x in 𝓝 (1:A), exp (l x) = x := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap (0:A) :=
    hasStrictFDerivAt_exp_zero
  refine ⟨h.localInverse exp _ _,?_,?_,?_⟩
  · simpa using h.localInverse_apply_image
  · simpa using! h.to_localInverse.hasFDerivAt
  · simpa using h.eventually_right_inverse

theorem product {f : ℝ → A} {L : A} (h : f 0 = 1) (hd : HasDerivAt f L 0) (t : ℝ) :
    Tendsto (fun n : ℕ => f (t / n) ^ n) atTop (𝓝 (exp (t • L))) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨l,hl,d,inv⟩ := logarithm (A := A)
  let g (s : ℝ) := f (t*s)
  have dg : HasDerivAt g (t • L) 0 := by
    have e : HasDerivAt f L (t*0) := by simpa using hd
    simpa using! e.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul t)
  have hg : g 0 = 1 := by simp [g,h]
  rw [← hg] at d inv
  have hv := (d.comp_hasDerivAt 0 dg).tendsto_slope_zero_right
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have he := exp_continuous.continuousAt.tendsto.comp (hv.comp ht)
  apply he.congr'
  filter_upwards [(dg.continuousAt.tendsto.comp
    (ht.mono_right nhdsWithin_le_nhds)).eventually inv] with n hn
  simp only [Function.comp_apply] at hn
  simp only [Function.comp_apply,zero_add,hg,hl,sub_zero,inv_inv,Nat.cast_smul_eq_nsmul,
    exp_nsmul,hn]
  simp [g,div_eq_mul_inv]


structure Flow (f : ℝ → A) : Prop where
  continuous : Continuous f
  start : f 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → f (s+t) = f s * f t

variable {f : ℝ → A}

theorem Flow.extension (h : Flow f) :
    ∃ (g : ℝ → A) (L : A), HasDerivAt g L 0 ∧ ∀ t, 0 ≤ t → g t = f t := by
  let F (u : ℝ) := ∫ x in (0:ℝ)..u, f x
  have hd (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
      (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt
  have ht : Tendsto (fun r : ℝ => r⁻¹ • F r) (𝓝[>] 0) (𝓝 1) := by
    simpa [F,h.start] using (hd 0).tendsto_slope_zero_right
  have hv : ∀ᶠ r : ℝ in 𝓝[>] 0, IsUnit (r⁻¹ • F r) :=
    ht.eventually (Units.isOpen.eventually_mem isUnit_one)
  obtain ⟨r,hr,w⟩ := (hv.and self_mem_nhdsWithin).exists
  obtain ⟨U,hU⟩ := hr
  have hi (t : ℝ) (hp : 0 ≤ t) : F (t+r) - F t = f t * F r := by
    unfold F
    rw [intervalIntegral.integral_interval_sub_left (h.continuous.intervalIntegrable _ _)
      (h.continuous.intervalIntegrable _ _)]
    have he := intervalIntegral.integral_comp_add_left (a := 0) (b := r) f t
    rw [add_zero] at he
    rw [← he]
    have hm := (ContinuousLinearMap.mul ℝ A (f t)).intervalIntegral_comp_comm
      (h.continuous.intervalIntegrable (μ := volume) 0 r)
    refine Eq.trans ?_ hm
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt (show 0 < r from w))] at hx
    exact h.add t x hp hx.1
  let g (t : ℝ) := (r⁻¹ • (F (t+r) - F t)) * (↑U⁻¹ : A)
  have d : HasDerivAt (fun t => F (t+r)) (f r) (0:ℝ) := by
    have e : HasDerivAt F (f r) (0+r) := by simpa using hd r
    simpa using! e.scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const r)
  refine ⟨g,_,((d.sub (hd 0)).const_smul r⁻¹).mul_const (↑U⁻¹ : A),?_⟩
  intro t hp
  unfold g
  rw [hi t hp,← mul_smul_comm,← hU,mul_assoc,Units.mul_inv,mul_one]


omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem Flow.iterate (h : Flow f) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    f (n*s) = f s ^ n := by
  induction n with
  | zero => simp [h.start]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h.add _ _ (by positivity) hs,ih,pow_succ]

theorem Flow.generator (h : Flow f) : ∃ L : A, ∀ t, 0 ≤ t → f t = exp (t • L) := by
  obtain ⟨g,L,d,e⟩ := h.extension
  refine ⟨L,?_⟩
  intro t ht
  have hp := product ((e 0 le_rfl).trans h.start) d t
  have hc : Tendsto (fun _ : ℕ => f t) atTop (𝓝 (exp (t • L))) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e _ (by positivity),← h.iterate _ (by positivity)]
    field_simp
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-- Continuity only on the physical half-line suffices. -/
theorem generator (f : ℝ → A) (hc : ContinuousOn f (Ici 0)) (h₀ : f 0 = 1)
    (hm : ∀ s t, 0 ≤ s → 0 ≤ t → f (s+t) = f s * f t) :
    ∃ L : A, ∀ t, 0 ≤ t → f t = exp (t • L) := by
  have h : Flow (fun t => f (max t 0)) := by
    refine ⟨hc.comp_continuous (continuous_id.max continuous_const) (fun t => show (0:ℝ) ≤ max t 0 from le_max_right t 0),
      by simpa using h₀,?_⟩
    intro s t hs ht
    simpa [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht)] using hm s t hs ht
  obtain ⟨L,hL⟩ := h.generator
  exact ⟨L,fun t ht => by simpa [max_eq_left ht] using hL t ht⟩


end
end Theory.Dynamics
