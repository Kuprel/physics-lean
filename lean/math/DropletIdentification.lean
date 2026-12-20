import math.CommonSignal
import math.DropletResponse

/-!
# Identification from one source and the large-rank resolution limit

This concerns the specified countable family of models. A patch of bulk
operators, or one carefully chosen scalar response, identifies the member.
For each fixed source the high-rank responses nevertheless coalesce.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource CyclicDictionary Set Filter Topology
open scoped InnerProductSpace

variable {n m : ℕ} [NeZero n] [NeZero m]
  {I : Type*} {d : I → Place} {p : Place}

theorem same_rank_of_patch (hd : closure (range d) ∈ 𝓝 p)
    {U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace m}
    (h : Dictionary (matrixReading n ∘ d) (particleReading m ∘ d) (empty n) (filled m) U) :
    n = m := by
  apply local_rank (p := p)
  refine mem_of_superset hd (closure_minimal ?_ (isClosed_eq (mean_cont _ (matrixBulk_cont n))
    (mean_cont _ (matrixBulk_cont m))))
  rintro _ ⟨i,rfl⟩
  change ⟪empty n, (matrixReading n ∘ d) i (empty n)⟫_ℂ =
    ⟪empty m, (matrixReading m ∘ d) i (empty m)⟫_ℂ
  rw [← U.inner_map_map, h.2, h.1, ← (unitary m).inner_map_map (empty m),
    (patch_dictionary m (d := d)).2, vacuum_map]

theorem patch_iff (hd : closure (range d) ∈ 𝓝 p) :
    (∃! U, Dictionary (matrixReading n ∘ d) (particleReading m ∘ d) (empty n) (filled m) U)
    ↔ n = m := by
  refine ⟨fun ⟨_,h,_⟩ => same_rank_of_patch hd h, ?_⟩
  rintro rfl
  exact patch_unique n hd

theorem identification {S : Set Spacetime} (hs : IsOpen S) (hne : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Current, tsupport J.val ⊆ S ∧ (∀ q, (J.val q).im = 0 ∧ ‖J.val q‖ < ε) ∧
      ∀ a b : ℕ, matrixResponse (a+1) J = particleResponse (b+1) J ↔ a = b := by
  obtain ⟨g,hg,hk,hsub,h⟩ := common_signal hs hne
  obtain ⟨M,hM⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport (hk.comp_left norm_zero)
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨t,ht,he⟩ := h 0 (ε / (|M| + 1)) (div_pos hε hp)
  refine ⟨scale (realTest hg hk) t, ?_, fun q => ?_, he⟩
  · refine Subset.trans (closure_mono ?_) hsub
    intro q hq
    exact fun eq => hq (by simp [SpatialSource.scale,realTest,show g q = 0 from eq])
  · change ((t:ℂ) * (g q : ℂ)).im = 0 ∧ ‖(t:ℂ) * (g q : ℂ)‖ < ε
    refine ⟨by simp, ?_⟩
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hp).mp ht.2)
    exact mul_le_mul_of_nonneg_left ((hM (mem_range_self q)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) ht.1.le

theorem resolution_limit (J : Current) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, ‖matrixResponse (a+1) J - particleResponse (b+1) J‖ < ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (generating_limit J).1.cauchySeq ε hε
  refine ⟨N,fun a ha b hb => ?_⟩
  rw [← bulk_response, ← dist_eq_norm]
  exact hN a ha b hb

end
end Theory.Droplet
