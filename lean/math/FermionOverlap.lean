import math.SheetMode

/-!
# Free Dirac sea on the real null line

Use the Fourier convention exp(2πi ξx) for reconstruction. The
negative frequencies are filled. In the chiral sector the excitation
energy of both a particle and a hole is 2πℏ|ξ|.
-/
namespace Theory.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def particle (g : Test) : H :=
  (show MemLp (upper g) 2 volume from ((spec g).memLp 2 two_ne_zero volume).indicator measurableSet_Ioi.nullMeasurableSet).toLp (upper g)
def hole (g : Test) : H :=
  (show MemLp (lower g) 2 volume from ((spec g).memLp 2 two_ne_zero volume).indicator measurableSet_Iic.nullMeasurableSet).toLp (lower g)
def mode (h : Test) : H := (spec h).toLp 2

theorem particle_ae (g : Test) : ⇑(particle g) =ᵐ[volume] upper g :=
  MemLp.coeFn_toLp _
theorem hole_ae (g : Test) : ⇑(hole g) =ᵐ[volume] lower g :=
  MemLp.coeFn_toLp _

theorem overlap (h : Test) {f : ℝ → ℂ} {u : H} (hi : Integrable f) (he : ⇑u =ᵐ[volume] f) :
    ⟪mode h,u⟫_ℂ = ∫ x, conj (h x) * wave f x := by
  rw [L2.inner_def]
  trans ∫ ξ, ⟪spec h ξ,f ξ⟫_ℂ
  · apply integral_congr_ae
    filter_upwards [(spec h).coeFn_toLp two_ne_zero,he] with ξ hξ h'ξ
    rw [mode,hξ,h'ξ]
  simpa [spec,SchwartzMap.fourier_coe,wave,RCLike.inner_apply,mul_comm (conj _)] using!
    VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := ℂ))
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner (h.integrable (μ := volume)) hi

namespace Setup
variable (D : Setup)

theorem cancel {x : ℝ} (hx : x ∉ tsupport D.g) :
    wave (lower D.g) x = -wave (upper D.g) x := by
  have he := split_wave D.g x
  rw [image_eq_zero_of_notMem_tsupport hx] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

theorem signal : ⟪mode D.detector,particle D.g⟫_ℂ ≠ 0 := by
  rw [overlap _ (upper_int _) (particle_ae _)]
  exact D.seen

theorem opposite {h : Test} (ht : tsupport h ⊆ Ioo D.a D.b) :
    ⟪mode h,hole D.g⟫_ℂ = -⟪mode h,particle D.g⟫_ℂ := by
  rw [overlap _ (upper_int _) (particle_ae _),overlap _ (lower_int _) (hole_ae _),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport h
  · rw [D.cancel (D.away (Ioo_subset_Icc_self (ht hx))),mul_neg]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem nonzero : particle D.g ≠ 0 ∧ hole D.g ≠ 0 ∧ mode D.detector ≠ 0 := by
  have hp := D.signal
  have hm := D.opposite D.inside
  exact ⟨fun h => hp (by rw [h,inner_zero_right]),fun h => hp (by
    rw [h,inner_zero_right,eq_comm,neg_eq_zero] at hm; exact hm),
    fun h => hp (by rw [h,inner_zero_left])⟩
end Setup


end
end Theory.NullFermion
