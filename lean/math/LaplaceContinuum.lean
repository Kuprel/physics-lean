import math.LaplaceDensity
import math.LaplaceConvolution

/-!
# The measure class of a convolution with a positive linear density

Each initial mass supplies Lebesgue measure up to a positive weight
on the open half-line above it. Rational cuts suffice to recover the
whole open half-line above the lowest support point.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

variable {B : Set ℝ} {c m : ℝ}

theorem linear_null (p : 0 < c) (s : MeasurableSet B) (x : ℝ) :
    linear c ((fun y => x+y) ⁻¹' B) = 0 ↔ volume (B ∩ Ioi x) = 0 := by
  have j : volume.restrict (Ioi 0) ≪ linear c := by
    apply withDensity_absolutelyContinuous' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y q
    exact (ENNReal.ofReal_pos.mpr (mul_pos p q)).ne'
  have k : linear c ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have u : ((fun y => x+y) ⁻¹' B) ∩ Ioi 0 = (fun y => x+y) ⁻¹' (B ∩ Ioi x) := by
    ext y
    simp only [mem_inter_iff,mem_preimage,mem_Ioi,lt_add_iff_pos_right]
  have v : volume.restrict (Ioi 0) ((fun y => x+y) ⁻¹' B) = volume (B ∩ Ioi x) := by
    rw [Measure.restrict_apply (s.preimage (by fun_prop)),u,measure_preimage_add]
  rw [← v]
  exact ⟨fun h => j h,fun h => k h⟩

theorem convolution_null (p : 0 < c) (s : MeasurableSet B) :
    (μ ∗ linear c) B = 0 ↔ ∀ᵐ x ∂μ, volume (B ∩ Ioi x) = 0 := by
  let := (linear_transform p.le).locally_finite
  have h : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  rw [Measure.conv,Measure.map_apply h s,Measure.measure_prod_null (s.preimage h)]
  exact eventually_congr (ae_of_all μ (linear_null p s))

theorem continuum_null (p : 0 < c) (s : MeasurableSet B)
    (e : ∀ b, μ (Iio b) = 0 ↔ b ≤ m) :
    (μ ∗ linear c) B = 0 ↔ volume (B ∩ Ioi m) = 0 := by
  rw [convolution_null p s]
  constructor
  · intro h
    have k (q : ℚ) : ∀ᵐ x ∂volume, m < (q:ℝ) → x ∈ B → (q:ℝ) < x → False := by
      by_cases u : m < (q:ℝ)
      · obtain ⟨y,b,v⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
          (mt (e (q:ℝ)).mp u.not_ge) (ae_restrict_of_ae h)
        filter_upwards [compl_mem_ae_iff.mpr v] with x w
        exact fun _ a j => w ⟨a,lt_trans b j⟩
      exact ae_of_all volume fun _ t => (u t).elim
    apply compl_mem_ae_iff.mp
    filter_upwards [ae_all_iff.mpr k] with x v
    intro w
    obtain ⟨q,a,b⟩ := exists_rat_btwn (mem_Ioi.mp w.2)
    exact v q a w.1 b
  intro h
  have v : ∀ᵐ x ∂μ, m ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact (e _).mpr le_rfl
  exact v.mono fun _ w => measure_mono_null (inter_subset_inter_right _ (Ioi_subset_Ioi w)) h

end
end Theory.LaplaceTests
