import FromAxioms.LightSheets

/-!
# The first caustic and the last regular cut

On a finite interval stop at the first zero of the Jacobi determinant
or at the prescribed endpoint, whichever comes first. The determinant
itself and its derivative have finite limits even when the expansion,
which uses the inverse Jacobi matrix, need not.
-/

namespace FromAxioms.LightSheets
noncomputable section
open Set Matrix Raychaudhuri Filter Topology MeasureTheory

/-- A cut chosen without assuming an invertible screen at the endpoint. -/
structure FirstCut (a : ℝ → ℝ) (L c : ℝ) : Prop where
  mem : c ∈ Icc 0 L
  regular : ∀ t ∈ Ico 0 c, 0 < a t
  terminal : c = L ∨ a c = 0

variable {a : ℝ → ℝ} {L c : ℝ}

theorem exists_firstCut (hL : 0 ≤ L) (ha : 0 < a 0) (hc : ContinuousOn a (Icc 0 L)) :
    ∃ c, FirstCut a L c := by
  let Z := Icc 0 L ∩ a ⁻¹' {0}
  have hz : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨c, hm, hl⟩ := (hz.insert L).exists_isLeast ⟨L, mem_insert _ _⟩
  have hmem : c ∈ Icc 0 L := hm.elim (fun e => e.symm ▸ right_mem_Icc.mpr hL) And.left
  refine ⟨c, hmem, ?_, hm.imp_right And.right⟩
  intro t ht
  by_contra! h
  have hi := hc.mono (Icc_subset_Icc_right (ht.2.le.trans hmem.2))
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht.1 hi (show (0 : ℝ) ∈ Icc (a t) (a 0) from
    ⟨h, ha.le⟩)
  have hum : u ∈ Z := ⟨⟨hu.1, hu.2.trans (ht.2.le.trans hmem.2)⟩, he⟩
  exact (hu.2.trans_lt ht.2).not_ge (hl (Or.inr hum))

theorem FirstCut.eq_end (h : FirstCut a L c) (hn : ∀ t ∈ Ico 0 L, a t ≠ 0) : c = L := by
  rcases h.mem.2.eq_or_lt with he | hl
  · exact he
  · exact h.terminal.resolve_right (hn c ⟨h.mem.1, hl⟩)

theorem FirstCut.pos (h : FirstCut a L c) (hL : 0 < L) (ha : 0 < a 0) : 0 < c := by
  rcases h.mem.1.eq_or_lt with he | hl
  · subst c
    exact (h.terminal.elim hL.ne ha.ne').elim
  · exact hl


theorem FirstCut.nonneg (h : FirstCut a L c) (ha : 0 < a 0)
    (hc : ContinuousAt a c) : 0 ≤ a c := by
  rcases h.mem.1.eq_or_lt with he | hl
  · exact he ▸ ha.le
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with t ht using (h.regular t ⟨ht.1.le, ht.2⟩).le

/-- The polynomial derivative of the signed area, including at rank loss. -/
def areaRate (M W : Screen) :=
  W 0 0 * M 1 1 + M 0 0 * W 1 1 - (W 0 1 * M 1 0 + M 0 1 * W 1 0)

variable {J V K : ℝ → Screen}

theorem area_derivative {t : ℝ} (hd : HasDerivAt J (V t) t) :
    HasDerivAt (fun r => (J r).det) (areaRate (J t) (V t)) t := by
  have e := (hasDerivAt_matrix_iff _ _ _).mp hd
  simp only [Matrix.det_fin_two, areaRate]
  exact ((e 0 0).fun_mul (e 1 1)).fun_sub ((e 0 1).fun_mul (e 1 0))

/-- The area-weighted expansion has a left limit even at a caustic. -/
theorem FirstCut.area_limits (h : FirstCut (fun r => (J r).det) L c) (hc : 0 < c)
    (hd : ∀ t ∈ Icc 0 c, Deviation J V K t) :
    Tendsto (fun t => (J t).det) (𝓝[<] c) (𝓝 (J c).det) ∧
    Tendsto (fun t => expansion J V t * (J t).det) (𝓝[<] c)
      (𝓝 (areaRate (J c) (V c))) := by
  have he := hd c (right_mem_Icc.mpr hc.le)
  refine ⟨(area_derivative he.velocity).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hj := continuousAt_of_hasDerivAt he.velocity
  have hv := continuousAt_of_hasDerivAt he.law
  have ht : ContinuousAt (fun t => areaRate (J t) (V t)) c := by
    have hp : Continuous (fun m : Screen × Screen => areaRate m.1 m.2) := by
      unfold areaRate
      fun_prop
    exact hp.continuousAt.comp (hj.prodMk_nhds hv)
  refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with t htt
  have d := (hd t (Ioo_subset_Icc_self htt)).velocity
  exact (area_derivative d).unique (area_rate J V t d (h.regular t ⟨htt.1.le, htt.2⟩).ne')


/-- Passing to a final cut in the flux integral uses only continuity.
In particular it needs no estimate on the unweighted expansion there. -/
theorem Beam.entropy_limit {B : Beam} (hc : 0 < c)
    (hs : ContinuousOn B.s (Icc 0 c)) (ha : ContinuousOn B.area (Icc 0 c)) :
    Tendsto B.entropy (𝓝[<] c) (𝓝 (B.entropy c)) := by
  have hi := (hs.mul ha).intervalIntegrable_of_Icc (μ := volume) hc.le
  have ht := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hc.le] at ht
  exact (ht c (right_mem_Icc.mpr hc.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hc))

/-- The constant-tidal example has its first zero strictly before π.
It would give a positive determinant again if continued past the zero. -/
theorem cosine_first_cut :
    FirstCut (fun t => (Real.cos t • (1 : Screen)).det) Real.pi (Real.pi / 2) := by
  have hp := Real.pi_pos
  refine ⟨⟨by positivity, by linarith⟩, ?_, Or.inr (by simp)⟩
  intro t ht
  have h := Real.cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1], ht.2⟩
  simp
  positivity

theorem cosine_caustic :
    let J := fun t => Real.cos t • (1 : Screen)
    let V := fun t => -Real.sin t • (1 : Screen)
    Tendsto (fun t => (J t).det) (𝓝[<] (Real.pi / 2)) (𝓝 0) ∧
      Tendsto (fun t => expansion J V t * (J t).det) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  simpa [areaRate] using cosine_first_cut.area_limits (by positivity)
    (fun t _ => example_bundle t)

end
end FromAxioms.LightSheets
