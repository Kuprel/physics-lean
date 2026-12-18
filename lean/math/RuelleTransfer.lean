import math.FrequencyTransfer

/-!
# Transfer of spectral support

Test the image of a vector against its own spectral projections. A
matrix element that vanishes outside a compact transfer set implies the
support inclusion for the entire output vector, and the adjoint has the
reflected transfer set.
-/
namespace Theory.Ruelle.World
open MeasureTheory Filter SpectralCharacters Set ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate Pointwise
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W : World H} {f : Event → ℂ} {A B : Op H}

theorem detect {x : H} {p : Event} (hp : p ∈ W.spec x)
    {O : Set Event} (ho : O ∈ 𝓝 p) : ∃ y, W.spec y ⊆ O ∧ ⟪y,x⟫_ℂ ≠ 0 := by
  obtain ⟨S,hs,hc,hn⟩ := exists_mem_nhds_isClosed_subset ho
  obtain ⟨F,hF,_,e⟩ := W.D.cyclic x
  let g : Lp ℂ 2 (W.D.μ x) := indicatorConstLp 2 hc.measurableSet (measure_ne_top _ _) (1:ℂ)
  have a : ⇑g =ᵐ[W.D.μ x] S.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have he : W.D.μ (F g) = (W.D.μ x).restrict S := by
    rw [e,distribution,← withDensity_indicator_one hc.measurableSet]
    apply withDensity_congr_ae
    filter_upwards [a] with q hq
    by_cases h : q ∈ S <;> simp [weight,hq,h]
  refine ⟨F g,?_,?_⟩
  · rw [spec, he]
    exact (Measure.support_subset_of_isClosed hc
      (ae_restrict_mem hc.measurableSet)).trans hn
  · have eq : ⟪F g, x⟫_ℂ = ⟪F g, F g⟫_ℂ := by
      calc
        _ = ⟪F g, F (vec (W.D.μ x) 0)⟫_ℂ := by rw [hF, W.D.zero]
        _ = _ := by
          rw [F.inner_map_map, F.inner_map_map, L2.inner_def, L2.inner_def]
          apply integral_congr_ae
          filter_upwards [a, vec_ae (μ := W.D.μ x) 0] with q hq hv
          by_cases h : q ∈ S <;> simp [hq,h,hv,SpectralCharacters.e]
    rw [eq, ne_eq, inner_self_eq_zero]
    intro h
    have hz := W.D.mass (F g)
    rw [he, Measure.real_def, Measure.restrict_apply_univ, h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      at hz
    exact (ENNReal.toReal_pos ((Measure.mem_support_iff_forall p).mp hp S hs).ne'
      (measure_ne_top _ _)).ne' hz

theorem Smear.transfer (h : W.Smear f A B) (hf : Integrable f)
    {K : Set Event} (hc : IsCompact K) (hs : ∀ p ∉ K, W.symbol f p = 0) :
    W.Transfer B K := by
  intro x k hk
  have hm : k ∈ W.spec x + K := by
    by_contra hn
    have he : IsClosed (W.spec x + K) :=
      Measure.isClosed_support.add_right_of_isCompact hc
    obtain ⟨y,hy,hz⟩ := detect hk (he.isOpen_compl.mem_nhds hn)
    apply hz
    apply h.vanish hf
    intro p hp q hq
    exact hs _ fun hqp => hy hq ⟨p,hp,q-p,hqp,add_sub_cancel ..⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := hm
  exact ⟨p,hp,by simpa using hq⟩

theorem Smear.adj (h : W.Smear f A B) :
    W.Smear (fun a => conj (f a)) (adjoint A) (adjoint B) := by
  intro x y
  rw [adjoint_inner_right, ← inner_conj_symm (B y) x, h, ← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  simp only [map_mul, inner_conj_symm, adjoint_inner_right]

theorem Smear.reverse_transfer (h : W.Smear f A B) (hf : Integrable f)
    {K : Set Event} (hc : IsCompact K) (hs : ∀ p ∉ K, W.symbol f p = 0) :
    W.Transfer (adjoint B) {p | -p ∈ K} := by
  have hf' : Integrable (fun a => conj (f a)) :=
    hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun a => by simp)
  apply h.adj.transfer hf' (show IsCompact (-K) from hc.neg)
  intro p hp
  have he := congrArg conj (hs (-p) hp)
  rw [symbol, ← integral_conj, map_zero] at he
  convert he using 1
  unfold symbol
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  simp [SpectralCharacters.e, ← Complex.exp_conj]

end
end Theory.Ruelle.World
