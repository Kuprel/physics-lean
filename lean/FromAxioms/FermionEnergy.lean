import FromAxioms.FermionOverlap

/-!
# Equal normalization and finite physical energies

Both packets come from one real test. Their normalizations agree even
though the two projections remove different halves of the spectrum.
All polynomial energy moments exist.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

theorem square_integral {f : ℝ → ℂ} {u : H} (he : ⇑u =ᵐ[volume] f) :
    ‖u‖^2 = ∫ ξ, ‖f ξ‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [he] with ξ e
  rw [inner_self_eq_norm_sq_to_K,e,Complex.ofReal_pow]
  rfl

theorem spectrum_sym (D : Setup) (ξ : ℝ) : spec D.g (-ξ) = conj (spec D.g ξ) := by
  simp only [spec,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul,← integral_conj,map_mul,D.real,← Complex.exp_conj,Complex.conj_ofReal,
    map_neg,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]

theorem balanced (D : Setup) : ‖particle D.g‖^2 = ‖hole D.g‖^2 := by
  rw [square_integral (particle_ae _),square_integral (hole_ae _),
    ← integral_neg_eq_self (fun ξ => ‖lower D.g ξ‖^2)]
  apply integral_congr_ae
  have ha : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [ha] with ξ hξ
  rcases lt_or_gt_of_ne hξ with h|h
  · simp [upper,lower,indicator_of_notMem,h.not_gt,not_le.mpr (neg_pos.mpr h)]
  · simp [upper,lower,h,h.le,spectrum_sym]

def finiteEnergy (u : H) :=
  ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖^k * ‖u ξ‖^2)

theorem moments (g : Test) {s : Set ℝ} {u : H}
    (he : ⇑u =ᵐ[volume] s.indicator (spec g)) : finiteEnergy u := by
  intro k
  have hi := ((spec g).integrable_pow_mul volume k).mul_const
    (SchwartzMap.seminorm ℝ 0 0 (spec g))
  refine hi.mono' ?_ ?_
  · exact (measurable_id.norm.pow_const k).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [he] with ξ hξ
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖^k * ‖u ξ‖^2)]
  rw [hξ, sq,← mul_assoc]
  by_cases h : ξ ∈ s
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ (spec g) ξ) (by positivity)
  · simp only [indicator_of_notMem h,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)

theorem energy (D : Setup) : finiteEnergy (particle D.g) ∧ finiteEnergy (hole D.g) :=
  ⟨moments D.g (s := Ioi 0) (particle_ae _),moments D.g (s := Iic 0) (hole_ae _)⟩


end
end FromAxioms.NullFermion
