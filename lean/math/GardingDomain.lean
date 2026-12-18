import math.PoincareOrbit

/-!
# Density of smooth vectors for the lifted Poincaré group

Average an orbit with a smooth compact bump evaluated on the inverse
group element. Left invariance puts all dependence on the translating
element into the bump. A bump supported near the identity tests any
nonzero vector with strictly positive real part, proving density.
-/
namespace Theory.PoincareDomain
open SpinPoincare SharpMass Filter Set MeasureTheory Topology
open scoped Matrix.Norms.Operator ContDiff InnerProductSpace Pointwise
noncomputable section

def rev (g : Lifted) := point g⁻¹

theorem rev_embedding : IsClosedEmbedding rev :=
  embedding.comp (Homeomorph.inv Lifted).isClosedEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Action H} (strong : ∀ x, Continuous (fun g => U g x))

def average (U : Action H) (f : Ambient → ℝ) (x : H) :=
  ∫ h : Lifted, f (rev h) • U h x ∂Measure.haar

variable {f : Ambient → ℝ}
include strong

theorem integrable (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (x : H) :
    Integrable (fun h : Lifted => f (rev h) • U h x) Measure.haar :=
  ((hf.continuous.comp rev_embedding.continuous).smul (strong x)).integrable_of_hasCompactSupport
    ((hc.comp_isClosedEmbedding rev_embedding).smul_right (f' := fun h => U h x))

variable [CompleteSpace H]

theorem translate_average (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (x : H)
    (g : Lifted) :
    U g (average U f x) = ∫ h : Lifted, f (point (h⁻¹ * g)) • U h x ∂Measure.haar := by
  let L := (U g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change L (average U f x) = _
  rw [average, ← L.integral_comp_comm (integrable strong hc hf x)]
  conv_rhs => rw [← integral_mul_left_eq_self _ g]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  simp only [map_smul, mul_inv_rev, inv_mul_cancel_right, rev,map_mul]
  rfl

theorem smooth_average_mem (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (x : H) :
    average U f x ∈ domain U := by
  obtain ⟨V,hv,hv'⟩ := exists_compact_mem_nhds (1 : Lifted)
  let K := V * (rev ⁻¹' tsupport f)
  have hk : IsCompact K := hv.mul (rev_embedding.isCompact_preimage hc)
  let a := fun h : Lifted => (rev h, U h x)
  let b := fun z : Ambient × (Ambient × H) => f (times z.2.1 z.1) • z.2.2
  have hb : ContDiff ℝ ∞ b :=
    (hf.comp (smooth_times contDiff_snd.fst contDiff_fst)).smul contDiff_snd.snd
  refine ⟨fun z => ∫ h in K, b (z,a h) ∂Measure.haar,
    smooth_average K hk a (rev_embedding.continuous.prodMk (strong x)) b hb, ?_⟩
  filter_upwards [hv'] with g hg
  rw [translate_average strong hc hf x g]
  simp only [b,a,rev,← point_mul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro h hn
  have hz : f (point (h⁻¹ * g)) = 0 := by
    by_contra hne
    apply hn
    refine ⟨g,hg,g⁻¹*h,?_,mul_inv_cancel_left ..⟩
    change rev (g⁻¹*h) ∈ tsupport f
    rw [rev, mul_inv_rev, inv_inv]
    exact subset_tsupport f hne
  rw [hz,zero_smul]

theorem total : CyclicIsometry.Total (fun y : domain U => y.val) := by
  intro x hx
  by_contra hn
  let r := fun g : Lifted => (⟪x,U g x⟫_ℂ).re
  have hr : Continuous r := Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) (strong x))
  have hp : 0 < r 1 := by
    change 0 < (⟪x,U 1 x⟫_ℂ).re
    rw [map_one]
    change 0 < (⟪x,x⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    simpa [← Complex.ofReal_pow] using (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hV : {g | 0 < r g} ∈ 𝓝 (1 : Lifted) :=
    (isOpen_lt continuous_const hr).mem_nhds hp
  rw [rev_embedding.nhds_eq_comap] at hV
  obtain ⟨V,hv,hs⟩ := Filter.mem_comap.mp hV
  obtain ⟨u,hu,hc,hf,hrange,hu1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hv
  have hpos : 0 < ∫ g : Lifted, u (rev g) * r g ∂Measure.haar := by
    have hh : Integrable (fun g => u (rev g) * r g) Measure.haar := by
      apply ((hf.continuous.comp rev_embedding.continuous).mul hr).integrable_of_hasCompactSupport
      exact (hc.comp_isClosedEmbedding rev_embedding).mul_right
    apply integral_pos_of_integrable_nonneg_nonzero
      ((hf.continuous.comp rev_embedding.continuous).mul hr) hh _ (x := 1)
    · exact (mul_pos (show 0 < u (rev 1) by rw [hu1]; exact zero_lt_one) hp).ne'
    · intro g
      by_cases h : u (rev g) = 0
      · simp [h]
      · exact mul_nonneg (hrange (mem_range_self (rev g))).1
          (le_of_lt (hs (show g ∈ rev ⁻¹' V from hu (subset_tsupport u h))))
  have he := hx ⟨average U u x,smooth_average_mem strong hc hf x⟩
  change ⟪average U u x,x⟫_ℂ = 0 at he
  have hq : ⟪x,average U u x⟫_ℂ = 0 := by rw [← inner_conj_symm,he,map_zero]
  rw [average,← integral_inner (integrable strong hc hf x)] at hq
  apply hpos.ne'
  have hi := (integrable strong hc hf x).const_inner (𝕜 := ℂ) x
  have hh := integral_re hi
  rw [hq, map_zero] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  refine ae_of_all _ fun g => ?_
  simp [r,← Complex.coe_smul,inner_smul_right]

theorem dense : Dense (domain U : Set H) := by
  have he := CyclicIsometry.full (total strong)
    (Submodule.isClosed_topologicalClosure (domain U))
    (fun x => (domain U).le_topologicalClosure x.property)
  intro x
  change x ∈ (domain U).topologicalClosure
  rw [he]
  trivial

end
end Theory.PoincareDomain
