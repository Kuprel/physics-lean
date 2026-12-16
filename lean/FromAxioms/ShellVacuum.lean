import FromAxioms.MomentumCells
import FromAxioms.MomentumEndpoint

/-!
# The positive-frequency vacuum two-point distribution

The Fourier variable is (k,E). We evaluate on a joint Schwartz test
of the coordinate difference in Fourier space, with measure d³k/(2ω).
A single integrable bound works down to zero mass in three dimensions.
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

abbrev Mom := K × ℝ
abbrev Test := 𝓢(Mom, ℂ)

def sizes : Finset (ℕ × ℕ) := Finset.Iic (4,0)
def size (f : Test) := 2^4 * sizes.sup (schwartzSeminormFamily ℂ Mom ℂ) f

theorem size_pos (f : Test) : 0 ≤ size f :=
  mul_nonneg (by norm_num) (apply_nonneg _ _)

theorem test_bound (f : Test) (k : K) (t : ℝ) : ‖f (k,t)‖ ≤ decay k * size f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (4,0))
    (k := 4) (n := 0) le_rfl le_rfl f (k,t)
  rw [norm_iteratedFDeriv_zero] at h
  rw [decay,le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [Prod.norm_def]
  gcongr
  exact le_max_left _ _

def onShell (m : ℝ) (k : K) : Mom := (k,energy m k)
def value (m : ℝ) (f : Test) (k : K) : ℂ :=
  ((2 * energy m k)⁻¹ : ℝ) • f (onShell m k)

theorem measurable (m : ℝ) (f : Test) : Measurable (value m f) := by
  have hc := f.continuous.measurable
  unfold value onShell
  fun_prop

theorem value_le (m : ℝ) (f : Test) (k : K) :
    ‖value m f k‖ ≤ (2 * energy m k)⁻¹ * (decay k * size f) := by
  have h := (norm_nonneg k).trans (lower m k)
  rw [value,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (test_bound f k _) (by positivity)

theorem major_bound (m : ℝ) (f : Test) : ∀ᵐ k, ‖value m f k‖ ≤ major k * size f := by
  filter_upwards [Measure.ae_ne (volume : Measure K) 0] with k hk
  have hp := norm_pos_iff.mpr hk
  have hs := size_pos f
  refine (value_le m f k).trans ?_
  rw [major,mul_assoc]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hp (by linarith [lower m k]))
    (by unfold decay; positivity)

theorem value_int (m : ℝ) (f : Test) : Integrable (value m f) :=
  (endpoint.mul_const _).mono' (measurable m f).aestronglyMeasurable (major_bound m f)


def twoPoint (m : ℝ) : Test →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ k, value m f k) ?_ ?_ ?_
  · intro f g
    rw [← integral_add (value_int m f) (value_int m g)]
    simp [value,smul_add]
  · intro a f
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards with k
    simp only [value,smul_apply]
    rw [smul_comm]
  · refine ⟨sizes,(∫ k, major k)*2^4,mul_nonneg (integral_nonneg major_nonneg) (by norm_num),
      fun f => ?_⟩
    refine (norm_integral_le_of_norm_le (endpoint.mul_const _) (major_bound m f)).trans_eq ?_
    rw [integral_mul_const,size,mul_assoc]

theorem twoPoint_apply (m : ℝ) (f : Test) : twoPoint m f = ∫ k, value m f k := rfl

def massShell (m : ℝ) := range (onShell m)

theorem shell_support (m : ℝ) (f : Test) (h : ∀ z ∈ massShell m, f z = 0) :
    twoPoint m f = 0 := by
  simp [twoPoint_apply,value,fun k => h _ (show onShell m k ∈ massShell m from ⟨k,rfl⟩)]

theorem positive_shell {m : ℝ} (hm : 0 < m) (z : Mom) :
    z ∈ massShell m ↔ 0 < z.2 ∧
      z.2^2 = (z.1 0)^2 + (z.1 1)^2 + (z.1 2)^2 + m^2 := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨by change 0 < energy m k; unfold energy; positivity,dispersion m k⟩
  · rintro ⟨hp,he⟩
    refine ⟨z.1,Prod.ext rfl ?_⟩
    change energy m z.1 = z.2
    rw [energy,← he,Real.sqrt_sq hp.le]


end
end FromAxioms.PeriodicVacuum
