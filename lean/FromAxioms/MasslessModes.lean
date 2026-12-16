import FromAxioms.ZeroMode

/-!
# Massless limit of nonzero modes and the zero-mode criterion
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

variable {ι : Type*} {u : Filter ι} {g : ι → Grid} {r : ι → ℝ}

theorem fixed_rest (g : Grid) (f : Test) :
    Tendsto (fun m => rest g m f) (𝓝 0) (𝓝 (rest g 0 f)) := by
  obtain ⟨R,hr,hg⟩ := has_shape g
  simp_rw [rest,(rest_series _ _ _).tsum_eq]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun m => ((omit_meas m f).comp g.snap_measurable).aestronglyMeasurable)
    (Eventually.of_forall fun m => rest_bound hr hg le_rfl m f)
    (endpoint.const_mul _) (Eventually.of_forall fun k => ?_)
  by_cases hk : g.snap k = 0
  · simp [omitZero,hk]
  · simp only [omitZero,if_neg hk]
    exact value_limit tendsto_id f tendsto_const_nhds
      ((norm_pos_iff.mpr hk).trans_le (lower 0 _))

theorem growing_rest [u.IsCountablyGenerated] (hg : Tendsto (fun i => (g i).step) u (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hs : ∀ᶠ i in u, Shape (g i) R) (hr : Tendsto r u (𝓝 0))
    (f : Test) : Tendsto (fun i => rest (g i) (r i) f) u (𝓝 (twoPoint 0 f)) := by
  simp_rw [rest,(rest_series _ _ _).tsum_eq,twoPoint_apply]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => ((omit_meas (r i) f).comp
      (g i).snap_measurable).aestronglyMeasurable)
    ((hs.and (step_small hg)).mono fun i ⟨hi,hj⟩ => rest_bound hR hi hj (r i) f)
    (endpoint.const_mul _) ?_
  filter_upwards [Measure.ae_ne (volume : Measure K) 0] with k hk
  refine (value_limit hr f (snap_limit hg k)
    ((norm_pos_iff.mpr hk).trans_le (lower _ _))).congr' ?_
  filter_upwards [(snap_limit hg k).eventually_ne hk] with i hi
  simp [omitZero,hi]

def HasLimit (u : Filter ι) (F : ι → ℂ) := ∃ z, Tendsto F u (𝓝 z)

/-- When the remaining modes converge, no cancellation can hide a
divergent periodic zero mode. -/
theorem limit_iff (hr : ∀ᶠ i in u, 0 < r i) {f : Test}
    (hs : HasLimit u (fun i => rest (g i) (r i) f)) :
    HasLimit u (fun i => modeSum (g i) (r i) f) ↔
      HasLimit u (fun i => zeroMode (g i) (r i) f) ∧ HasLimit u (fun i => rest (g i) (r i) f) := by
  obtain ⟨s,hs⟩ := hs
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨⟨z-s,(hz.sub hs).congr' ?_⟩,s,hs⟩
    filter_upwards [hr] with i hi
    rw [separate hi,add_sub_cancel_right]
  · rintro ⟨⟨z,hz⟩,_⟩
    exact ⟨z+s,(hz.add hs).congr' (hr.mono fun i hi => (separate hi _ _).symm)⟩

theorem zero_slope {f : Test} (hf : f (0,0) = 0) :
    Tendsto (fun m : ℝ => m⁻¹ • f (0,m)) (𝓝[>] 0) (𝓝 (deriv (fun x : ℝ => f (0,x)) 0)) := by
  have hd : Differentiable ℝ (fun x : ℝ => f (0,x)) :=
    f.differentiable.comp (g := (⇑f)) (f := fun x : ℝ => ((0:K),x)) (by fun_prop)
  simpa [hf] using (hd 0).hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)


theorem zero_decompose (g : Grid) (m : ℝ) (f : Test) :
    zeroMode g m f = (g.weight / 2) • (m⁻¹ • f (0,m)) := by
  rw [zeroMode,smul_smul,div_mul_eq_div_div,div_eq_mul_inv]

theorem zero_fixed (g : Grid) (f : Test) :
    HasLimit (𝓝[>] 0) (fun m => zeroMode g m f) ↔ f (0,0) = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have h0 : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (by exact tendsto_id)
    have he := h0.smul hz
    have ht : Tendsto (fun m : ℝ => f (0,m)) (𝓝[>] 0) (𝓝 (f (0,0))) :=
      f.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds h0)
    have hv := ht.const_smul (g.weight / 2)
    have ha : (0:ℝ) • z = (g.weight / 2) • f (0,0) := by
      refine tendsto_nhds_unique (he.congr' ?_) hv
      filter_upwards [self_mem_nhdsWithin] with m hm
      have hp : 0 < m := hm
      rw [zero_decompose,smul_comm m,smul_inv_smul₀ hp.ne']
    have hw : 0 < g.weight := Finset.prod_pos fun i _ => g.pos i
    rw [zero_smul] at ha
    exact (smul_eq_zero.mp ha.symm).resolve_left (by positivity)
  · intro hf
    simp_rw [zero_decompose]
    exact ⟨_,(zero_slope hf).const_smul _⟩


theorem fixed_box (g : Grid) (f : Test) :
    HasLimit (𝓝[>] 0) (fun m => modeSum g m f) ↔ f (0,0) = 0 := by
  have h : HasLimit (𝓝[>] 0) (fun m => rest g m f) :=
    ⟨_,(fixed_rest g f).mono_left nhdsWithin_le_nhds⟩
  exact (limit_iff (u := 𝓝[>] (0:ℝ)) (g := fun _ => g) (r := id) (f := f)
    self_mem_nhdsWithin h).trans ((and_iff_left h).trans (zero_fixed g f))

theorem massless_criterion [u.IsCountablyGenerated]
    (hg : Tendsto (fun i => (g i).step) u (𝓝 0)) {R : ℝ} (hR : 0 < R)
    (hs : ∀ᶠ i in u, Shape (g i) R) (hr : Tendsto r u (𝓝[>] 0)) (f : Test) :
    HasLimit u (fun i => modeSum (g i) (r i) f) ↔
      HasLimit u (fun i => zeroMode (g i) (r i) f) ∧
      HasLimit u (fun i => rest (g i) (r i) f) := by
  obtain ⟨h,hp⟩ := tendsto_nhdsWithin_iff.mp hr
  exact limit_iff hp ⟨_,growing_rest hg hR hs h f⟩


end
end FromAxioms.PeriodicVacuum
