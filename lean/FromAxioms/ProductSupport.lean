import FromAxioms.Postselection

/-!
# Supporting functionals for possibly nonclosed preparation cones

A point lies in a convex cone if all its nonnegative functionals
are nonnegative there and only those vanishing on the entire cone
can vanish there. We work on its span so this also covers faces.
-/
namespace FromAxioms.ProductSupport
open Apart Set
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem inside {C : Set V} (hc : Convex ℝ C) (h0 : 0 ∈ C)
    (hs : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C) {x : V}
    (h : ∀ f : Module.Dual ℝ V, (∀ v ∈ C, 0 ≤ f v) →
      0 ≤ f x ∧ (f x = 0 → ∀ v ∈ C, f v = 0)) : x ∈ C := by
  let W := Submodule.span ℝ C
  have hx : x ∈ W := by
    by_contra hn
    obtain ⟨g,hg,hg'⟩ := (0 : Module.Dual ℝ W).exists_extend_of_notMem hn (-1)
    have hz (v) (hv : v ∈ C) : g v = 0 :=
      LinearMap.congr_fun hg ⟨v,Submodule.subset_span hv⟩
    have := (h g fun v hv => (hz v hv).ge).1
    linarith
  let Y := coords W
  let A := W.subtype ⁻¹' C
  let B := Y '' A
  have hB : Convex ℝ B := (hc.linear_preimage W.subtype).linear_image Y.toLinearMap
  have hz : 0 ∈ B := ⟨0,h0,map_zero Y⟩
  have gen (f : Module.Dual ℝ W) (hf : ∀ v ∈ A, f v = 0) : f = 0 := by
    obtain ⟨g,hg⟩ := f.exists_extend
    have he : W ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      intro v hv
      let w : W := ⟨v,Submodule.subset_span hv⟩
      exact (LinearMap.congr_fun hg w).trans (hf w hv)
    ext w
    exact (LinearMap.congr_fun hg w).symm.trans (he w.property)
  have hint : (interior B).Nonempty := by
    rw [hB.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ ⟨0,hz⟩]
    by_contra hn
    obtain ⟨w,hw⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hn)
    obtain ⟨f,hf,hf'⟩ := (0 : Module.Dual ℝ (vectorSpan ℝ B)).exists_extend_of_notMem
      hw.2 1
    have he := gen (f ∘ₗ Y.toLinearMap) fun v hv => by
      have hh : Y v ∈ vectorSpan ℝ B := by
        simpa using vsub_mem_vectorSpan ℝ (show Y v ∈ B from ⟨_,hv,rfl⟩) hz
      exact LinearMap.congr_fun hf ⟨_,hh⟩
    obtain ⟨v,rfl⟩ := Y.surjective w
    exact one_ne_zero (hf'.symm.trans (LinearMap.congr_fun he v))
  let u : W := ⟨x,hx⟩
  suffices Y u ∈ B by
    exact (Y.injective.mem_set_image.mp this : u ∈ A)
  by_contra hnot
  obtain ⟨f,hf,hf'⟩ := geometric_hahn_banach_of_nonempty_interior_point hB
    (fun he => hnot (interior_subset he)) hint
  have hp := hf' 0 hz
  rw [map_zero] at hp
  obtain ⟨g,hg⟩ := (-(f.toLinearMap ∘ₗ Y.toLinearMap)).exists_extend
  have eq (w : W) : g w.val = -f (Y w) := LinearMap.congr_fun hg w
  have hg' (z) (hz : z ∈ C) : 0 ≤ g z := by
    let w : W := ⟨z,Submodule.subset_span hz⟩
    change 0 ≤ g w.val
    rw [eq,neg_nonneg]
    by_contra! ht
    let r := (f (Y u)+1) / f (Y w)
    have hr : 0 < r := by unfold r; positivity
    have he := hf' (Y (r • w)) ⟨_,hs z hz r hr.le,rfl⟩
    rw [map_smul,map_smul,smul_eq_mul,show r * f (Y w) = f (Y u)+1 from
      div_mul_cancel₀ _ ht.ne'] at he
    linarith
  obtain ⟨hu,hvan⟩ := h g hg'
  have hgu : g x = 0 := hu.antisymm' ((eq u).trans_le (neg_nonpos.mpr hp))
  have hzero := gen (f.toLinearMap ∘ₗ Y.toLinearMap) fun v hv =>
    neg_eq_zero.mp ((eq v).symm.trans (hvan hgu _ hv))
  apply hf
  ext w
  obtain ⟨v,rfl⟩ := Y.surjective w
  exact LinearMap.congr_fun hzero v

end
end FromAxioms.ProductSupport
