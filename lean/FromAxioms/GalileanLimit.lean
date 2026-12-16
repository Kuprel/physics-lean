import FromAxioms.GalileanPackets

/-!
# The strong Galilean limit on massive packets

Smooth compactly supported wave packets are compared in one L² space.
Over a compact range of inverse light speeds the inverse boosts carry
the support into a single compact region. Integrating the squared
difference there upgrades continuity to norm convergence.
-/

namespace FromAxioms.GalileanLimit

open GalileanKinematics GalileanPackets MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem norm_sq {f : Momentum → V} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  let _ := InnerProductSpace.rclikeToReal ℂ V
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq]

private theorem norm_limit (F : ℝ → Momentum → V) (hF : Continuous (Function.uncurry F))
    (hmem : ∀ q, MemLp (F q) 2 volume) {K : Set Momentum} (hc : IsCompact K)
    (hk : ∀ q ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∉ K, F q p = 0) :
    Tendsto (fun q => (hmem q).toLp (F q)) (𝓝 0) (𝓝 ((hmem 0).toLp (F 0))) := by
  let g := fun q p => ‖F q p - F 0 p‖ ^ 2
  have h₀ : Continuous (fun p => F 0 p) := hF.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (Function.uncurry g) :=
    (hF.sub (h₀.comp continuous_snd)).norm.pow 2
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hg hc
  have ht : Tendsto (fun q => ∫ p in K, g q p) (𝓝 0) (𝓝 0) := by
    simpa [g] using hi.tendsto 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ht.sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with q hq
  have he : ∀ p ∉ K, g q p = 0 := by
    intro p hp
    simp [g,hk q hq p hp,hk 0 (by constructor <;> norm_num) p hp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he, ← MemLp.toLp_sub,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq]
  rfl

variable {m : ℝ} (hm : 0 < m) (D : Rot →* Module.End ℂ V) (hD : ContinuousSpin D)
  (u a : Momentum) (t : ℝ) {f : Momentum → V} (hf : Continuous f) (hk : HasCompactSupport f)

include hD hf hk in
theorem stripped_mem (c : Set.Ioi (0 : ℝ)) :
    MemLp (stripped hm D c.property u a t f) 2 volume := by
  exact (exact_action hm D (show 0 < c.val from c.property) u a t f).symm ▸
    action_mem hm D hD u a t hf hk c.val⁻¹

include hm in
theorem galilean_mem (hf : Continuous f) (hk : HasCompactSupport f) :
    MemLp (galilean m u a t f) 2 volume := by
  have h : ContinuousSpin (1 : Rot →* Module.End ℂ V) := continuous_snd
  rw [← at_zero hm (1 : Rot →* Module.End ℂ V)]
  exact action_mem hm _ h u a t hf hk _

/-- Strong convergence on the smooth, compactly supported domain, for
arbitrary boost direction, spatial displacement and time translation. -/
theorem contraction (h : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun c : Set.Ioi (0 : ℝ) =>
      (stripped_mem hm D hD u a t h.continuous hs c).toLp _)
      atTop (𝓝 ((galilean_mem hm u a t h.continuous hs).toLp _)) := by
  obtain ⟨K,hK,hk⟩ := support_in hm D u a t hs (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have ht := norm_limit _ (continuous_action hm D hD u a t h.continuous)
    (action_mem hm D hD u a t h.continuous hs) hK hk
  have ht' : Tendsto (fun c : Set.Ioi (0 : ℝ) => c.val) atTop atTop :=
    tendsto_Ioi_atTop.mp tendsto_id
  have e := ht.comp (tendsto_inv_atTop_zero.comp ht')
  have match₀ := MemLp.toLp_congr (action_mem hm D hD u a t h.continuous hs 0)
    (galilean_mem hm u a t h.continuous hs) (Eventually.of_forall fun p =>
      congrFun (at_zero hm D u a t f) p)
  rw [← match₀]
  apply e.congr'
  filter_upwards with c
  exact MemLp.toLp_congr (action_mem hm D hD u a t h.continuous hs c.val⁻¹)
    (stripped_mem hm D hD u a t h.continuous hs c)
    (Eventually.of_forall fun p => congrFun (exact_action hm D c.property u a t f).symm p)

end
end FromAxioms.GalileanLimit
