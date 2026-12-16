import FromAxioms.FermionTails

/-!
# Choosing a detector strictly inside the slab

A real smooth compactly supported detector overlaps the particle.
The hole overlaps the very same detector, with the opposite amplitude.
The interval is chosen after splitting the packet, before the bit is sent.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff SchwartzMap ComplexConjugate InnerProductSpace

def realTest (f : ℝ → ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) : Test :=
  (hc.smul_right (f' := fun _ => (1:ℂ))).toSchwartzMap (hd.smul contDiff_const)

structure Setup where
  g : Test
  real : ∀ x, conj (g x) = g x
  a : ℝ
  b : ℝ
  width : a < b
  away : Icc a b ⊆ (tsupport g)ᶜ
  detector : Test
  inside : tsupport detector ⊆ Ioo a b
  seen : (∫ x, conj (detector x) * wave (upper g) x) ≠ 0

theorem exists_setup : Nonempty Setup := by
  let f : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g := realTest f f.hasCompactSupport f.contDiff
  have hc : HasCompactSupport ⇑g := f.hasCompactSupport.smul_right
  have hg : spec g 0 ≠ 0 := by
    have he : spec g 0 = (↑(∫ x, f x) : ℂ) := by
      rw [spec,SchwartzMap.fourier_coe,fourier_eq]
      simp
      change (∫ x, f x • (1:ℂ)) = _
      rw [integral_smul_const,Complex.real_smul,mul_one]
    rw [he]
    exact_mod_cast (f.integral_pos (μ := volume)).ne'
  obtain ⟨x,hx,hg'⟩ := Set.not_subset.mp (show ¬Function.support (wave (upper g)) ⊆
      tsupport g from fun h => tail g hg (.of_support_subset_isCompact hc h))
  obtain ⟨a,b,_,hs,hd⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isClosed_tsupport g).isOpen_compl.mem_nhds hg')
  have h : x ∈ Ioo a b := by rwa [← interior_Icc,mem_interior_iff_mem_nhds]
  have hw := wave_cont (upper_int g)
  by_contra hn
  have hz : ∀ᵐ y ∂volume, y ∈ Ioo a b → wave (upper g) y = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.locallyIntegrable.locallyIntegrableOn _)
    intro k hk hkc hks
    by_contra hne
    refine hn ⟨g,?_,a,b,h.1.trans h.2,hd,realTest k hkc hk,
      (tsupport_smul_subset_left k (fun _ => (1:ℂ))).trans hks,?_⟩
    · intro y
      change conj (f y • (1:ℂ)) = f y • (1:ℂ)
      simp [Complex.real_smul]
    · change (∫ y, conj (k y • (1:ℂ)) * wave (upper g) y) ≠ 0
      simpa only [Complex.real_smul,mul_one,Complex.conj_ofReal] using hne
  have hp := (isOpen_Ioo.inter hw.isOpen_support).measure_pos volume ⟨x,h,hx⟩
  apply hp.ne'
  exact measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun _ e h' => h'.2 (e h'.1))


end
end FromAxioms.NullFermion
