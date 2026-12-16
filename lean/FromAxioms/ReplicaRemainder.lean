import FromAxioms.NullKernelSum

/-!
# Converting a variation in field amplitude to a variation in area

The one-particle amplitude is proportional to √A. At zero amplitude
its parity removes the linear response. A second derivative at zero
suffices to get the o(A) error. The field-theoretic input still
needed is the value of this amplitude Hessian from the replica trick.
-/
namespace FromAxioms.NullEntropy
open MeasureTheory Filter Topology Real Set Asymptotics
open scoped ComplexConjugate
noncomputable section
variable {F V : ℝ → ℝ} {q : ℝ}

theorem even_zero (h : ∀ᶠ t in 𝓝 (0:ℝ), F (-t) = F t)
    (hd : HasDerivAt F (V 0) 0) : V 0 = 0 := by
  have ht : HasDerivAt F (V 0) (-(0:ℝ)) := by simpa
  have d := ht.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have e := hd.unique (d.congr_of_eventuallyEq (h.mono fun _ ht => ht.symm))
  linarith

theorem remainder (h : ∀ᶠ t in 𝓝 (0:ℝ), F (-t) = F t) (base : F 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (V t) t)
    (hv : HasDerivAt V (2*q) 0) :
    (fun A => F (√A) - A*q) =o[𝓝[>] 0] (fun A : ℝ => A) := by
  have h0 := hd.self_of_nhds
  have v0 := even_zero h h0
  have sq (t : ℝ) : HasDerivAt (fun x => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have hl : Tendsto (fun t => F t/t^2) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (hd.filter_mono nhdsWithin_le_nhds)
      (Eventually.of_forall sq)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero two_ne_zero (ne_of_gt ht)
    · simpa only [base] using h0.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    · simpa using (sq 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    have e := hv.tendsto_slope_zero_right.div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at e
    refine e.congr fun t => ?_
    rw [zero_add,v0,sub_zero,smul_eq_mul]
    ring
  have hs : Tendsto (fun A => √A) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using continuous_sqrt.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with A ha
    exact sqrt_pos.mpr ha
  rw [isLittleO_iff_tendsto (by intro A ha; simp [ha,base])]
  have e := (hl.comp hs).sub_const q
  rw [sub_self] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  have hp : 0 < A := hA
  rw [Function.comp_apply,sq_sqrt hp.le,sub_div,mul_div_cancel_left₀ _ hp.ne']

theorem amplitude_bound {ι : Type*} (μ : Measure ℝ) [SFinite μ] {K : ι → ℝ}
    {f : ι → ι → ℝ → ℝ → ℂ} (hz : Summable (weight K))
    (hr : ∀ i j r θ, f j i r (-θ) = conj (f i j r θ)) {g : ℝ → ℝ}
    (hi : ∀ i j, Integrable (fun r => ‖mode (f i j) r‖) μ)
    (hg : Integrable g μ)
    (hb : ∀ i, ∀ s : Finset ι, ∀ᵐ r ∂μ, √(∑ j ∈ s, ‖mode (f i j) r‖^2) ≤ g r)
    (T S₂ : ℝ → ℝ) (ℏ E : ℝ)
    (localEnergy : Tendsto T (𝓝[>] 0) (𝓝 E))
    (even : ∀ᶠ t in 𝓝 (0:ℝ), F (-t) = F t) (base : F 0 = 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt F (V t) t)
    (kernel : HasDerivAt V (2*∑' p, term μ K f p) 0)
    (split : ∀ᶠ A in 𝓝[>] (0:ℝ), S₂ A = A*(2*π*T A/ℏ) + F (√A)) :
    ∃ L ≤ 2*π*E/ℏ, Tendsto (fun A => S₂ A/A) (𝓝[>] 0) (𝓝 L) := by
  have hs := summable_kernel hz hr hi hg hb
  refine small_area μ K f hr hs.hasSum T S₂ (fun _ => 0) _ ℏ E localEnergy
    (remainder even base hd kernel) ?_
  filter_upwards [split] with A ha
  rw [ha]
  ring
end
end FromAxioms.NullEntropy
