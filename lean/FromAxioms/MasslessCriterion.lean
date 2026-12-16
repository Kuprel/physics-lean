import FromAxioms.MasslessModes

/-!
# Local scalar tests at zero mass

For boxes expanding with bounded aspect ratios, a test vanishing at
the origin has a universal limit. Otherwise the only additional datum
is the limiting ratio of a momentum cell volume to twice the mass.
At fixed volume the test must vanish at the origin.
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

variable {ι : Type*} {u : Filter ι} {g : ι → Grid} {r : ι → ℝ}

theorem weight_limit (hg : Tendsto (fun i => (g i).step) u (𝓝 0)) :
    Tendsto (fun i => (g i).weight) u (𝓝 0) := by
  simp only [Grid.weight,Fin.prod_univ_three]
  have h (j : Fin 3) : Tendsto (fun i => (g i).step j) u (𝓝 0) := tendsto_pi_nhds.mp hg j
  simpa only [mul_zero] using ((h 0).mul (h 1)).mul (h 2)

theorem origin_limit (hr : Tendsto r u (𝓝 0)) (f : Test) :
    Tendsto (fun i => f (0,r i)) u (𝓝 (f (0,0))) :=
  f.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hr)

theorem no_origin (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    (hr : Tendsto r u (𝓝[>] 0)) {f : Test} (hf : f (0,0) = 0) :
    Tendsto (fun i => zeroMode (g i) (r i) f) u (𝓝 0) := by
  have ht := ((weight_limit hg).div_const 2).smul ((zero_slope hf).comp hr)
  simp only [zero_div,zero_smul] at ht
  simp_rw [zero_decompose]
  exact ht

def ratio (g : Grid) (m : ℝ) := g.weight / (2*m)

theorem ratio_necessary (hr : Tendsto r u (𝓝 0)) {f : Test} (hf : f (0,0) ≠ 0)
    (hz : HasLimit u (fun i => zeroMode (g i) (r i) f)) :
    ∃ c : ℝ, Tendsto (fun i => ratio (g i) (r i)) u (𝓝 c) := by
  obtain ⟨z,hz⟩ := hz
  have ht := origin_limit hr f
  have he := Complex.continuous_re.continuousAt.tendsto.comp (hz.div ht hf)
  refine ⟨_,he.congr' ?_⟩
  filter_upwards [ht.eventually_ne hf] with i hi
  change (((ratio (g i) (r i)) • f (0,r i)) / f (0,r i)).re = _
  rw [Complex.real_smul,mul_div_cancel_right₀ _ hi,Complex.ofReal_re]

variable [u.IsCountablyGenerated]

theorem massless_local (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hs : ∀ᶠ i in u, Shape (g i) R)
    (hr : Tendsto r u (𝓝[>] 0)) (f : Test) :
    HasLimit u (fun i => modeSum (g i) (r i) f) ↔
      f (0,0) = 0 ∨ ∃ c : ℝ, Tendsto (fun i => ratio (g i) (r i)) u (𝓝 c) := by
  have ht := (tendsto_nhdsWithin_iff.mp hr).1
  rw [massless_criterion hg hR hs hr, and_iff_left
    (show HasLimit u (fun i => rest (g i) (r i) f) from ⟨_,growing_rest hg hR hs ht f⟩)]
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr (fun hf => ratio_necessary ht hf h)
  · rintro (hf|⟨c,hc⟩)
    · exact ⟨_,no_origin hg hr hf⟩
    · exact ⟨_,hc.smul (origin_limit ht f)⟩

theorem massless_value (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hs : ∀ᶠ i in u, Shape (g i) R)
    (hr : Tendsto r u (𝓝[>] 0)) (f : Test) {c : ℝ}
    (hc : Tendsto (fun i => ratio (g i) (r i)) u (𝓝 c)) :
    Tendsto (fun i => modeSum (g i) (r i) f) u (𝓝 (c • f (0,0) + twoPoint 0 f)) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  exact ((hc.smul (origin_limit ht f)).add (growing_rest hg hR hs ht f)).congr'
    (hp.mono fun i hi => (separate hi _ _).symm)


theorem universal_limit (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hs : ∀ᶠ i in u, Shape (g i) R)
    (hr : Tendsto r u (𝓝[>] 0)) {f : Test} (hf : f (0,0) = 0) :
    Tendsto (fun i => modeSum (g i) (r i) f) u (𝓝 (twoPoint 0 f)) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  have h := (no_origin hg hr hf).add (growing_rest hg hR hs ht f)
  rw [zero_add] at h
  exact h.congr' (hp.mono fun i hi => (separate hi _ _).symm)

theorem after_infinite_volume (f : Test) :
    Tendsto (fun m => twoPoint m f) (𝓝 0) (𝓝 (twoPoint 0 f)) := by
  simp_rw [twoPoint_apply]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun m => (measurable m f).aestronglyMeasurable)
    (Eventually.of_forall fun m => major_bound m f) (endpoint.mul_const _) ?_
  filter_upwards [positive 0] with k hk
  exact value_limit tendsto_id f tendsto_const_nhds hk


end
end FromAxioms.PeriodicVacuum
