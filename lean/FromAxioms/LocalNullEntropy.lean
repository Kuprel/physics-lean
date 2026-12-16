import FromAxioms.ShrinkingPatch
import FromAxioms.ModularCut

/-!
# The local null entropy bound for regular cuts

S is vacuum-subtracted. Its second variation has a local density σ
and a measurable off-diagonal kernel K. The flux density T is the
null stress at affine parameter zero. The theorem uses regular
modular data for each sufficiently small patch. It does not take
the limit of S''/A as an input.
-/
namespace FromAxioms.CutEntropy
open Set Filter Topology MeasureTheory Real
noncomputable section
variable {X : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableAdd X]
    {m : Measure X} [m.IsAddRightInvariant] [SFinite m]
    {K : X → X → ℝ} {g : X → ℝ}

theorem kernel_integrable (hk : Measurable (Function.uncurry K))
    (hg : Integrable g m) (dom : ∀ z y, ‖K z y‖ ≤ g (y-z))
    {s : Set X} (hs : m s < ⊤) :
    Integrable (Function.uncurry K) ((m.restrict s).prod (m.restrict s)) := by
  refine (integrable_prod_iff hk.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
  · apply Integrable.integrableOn (μ:=m)
    exact ((measurePreserving_sub_right m z).integrable_comp_of_integrable hg).mono'
      (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (dom z))
  have e : StronglyMeasurable (Function.uncurry fun z y => ‖K z y‖) :=
    hk.norm.stronglyMeasurable
  refine (integrableOn_const (C:=∫ y, g y ∂m) hs.ne).mono'
    e.integral_prod_right.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have h := (measurePreserving_sub_right m z).integrable_comp_of_integrable hg
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) h.integrableOn
    (ae_of_all _ (dom z))).trans ?_
  have hn : 0 ≤ᵐ[m] (g ∘ fun y => y-z) :=
    ae_of_all _ fun y => (norm_nonneg _).trans (dom z y)
  exact (setIntegral_le_integral h hn).trans_eq (integral_sub_right_eq_self g z)

variable [TopologicalSpace X] {x : X} {P : ℝ → Set X} {σ T : X → ℝ}
    {S₂ : ℝ → ℝ}

theorem variation_limit (B : Patches m x P) (hc : ContinuousAt σ x)
    (hi : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn σ (P A) m)
    (hk : Measurable (Function.uncurry K)) (hg : Integrable g m)
    (dom : ∀ z y, ‖K z y‖ ≤ g (y-z))
    (h : ∀ᶠ A in 𝓝[>] (0:ℝ), S₂ A = (∫ y in P A, σ y ∂m) +
      ∫ p in P A ×ˢ P A, K p.1 p.2 ∂m.prod m) :
    Tendsto (fun A => S₂ A/A) (𝓝[>] 0) (𝓝 (σ x)) := by
  have e := (B.mean hc hi).add (off_diagonal hg dom B.small B.finite B.area)
  rw [add_zero] at e
  refine e.congr' ?_
  filter_upwards [h,B.finite] with A ha hf
  rw [ha,add_div,← Measure.prod_restrict,integral_prod (fun p : X × X => K p.1 p.2) (kernel_integrable hk hg dom hf)]

theorem qnec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Param} {ℏ : ℝ} {F S V : ℝ → ℝ → ℝ}
    (B : Patches m x P)
    (hc : ContinuousAt σ x) (ht : ContinuousAt T x)
    (hi : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn σ (P A) m ∧ IntegrableOn T (P A) m)
    (hk : Measurable (Function.uncurry K)) (hg : Integrable g m)
    (dom : ∀ z y, ‖K z y‖ ≤ g (y-z))
    (h : ∀ᶠ A in 𝓝[>] (0:ℝ), S₂ A = (∫ y in P A, σ y ∂m) +
      ∫ p in P A ×ˢ P A, K p.1 p.2 ∂m.prod m)
    (data : ∀ᶠ A in 𝓝[>] (0:ℝ), Nonempty (Cut H μ ℏ (F A) (S A)) ∧
      F A 0 = (∫ y in P A, T y ∂m) ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (S A) (V A t) t) ∧ HasDerivAt (V A) (S₂ A) 0) :
    Tendsto (fun A => S₂ A/A) (𝓝[>] 0) (𝓝 (σ x)) ∧ σ x ≤ 2*π*T x/ℏ := by
  have l := variation_limit B hc (hi.mono fun _ he => he.1) hk hg dom h
  have r := (B.mean ht (hi.mono fun _ he => he.2)).const_mul (2*π/ℏ)
  refine ⟨l,?_⟩
  rw [div_mul_eq_mul_div] at r
  apply le_of_tendsto_of_tendsto l r
  filter_upwards [data,self_mem_nhdsWithin] with A ha hp
  obtain ⟨⟨U⟩,hf,hd,h₂⟩ := ha
  rw [← mul_div_assoc,← hf]
  exact div_le_div_of_nonneg_right (U.bound hd h₂) (le_of_lt hp)
end
end FromAxioms.CutEntropy
