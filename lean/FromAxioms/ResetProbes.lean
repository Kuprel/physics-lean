import FromAxioms.ResetPlancherel

/-!
# Point probes with a common, positive frequency regulator

Split the Poisson test at frequency zero. Its vacuum projection is
the negative-frequency half, including the normalization and sign.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

open Classical in
def asVec (k : ℝ → ℂ) : H :=
  if h : MemLp k 2 volume then h.toLp k else 0

theorem asVec_ae {k : ℝ → ℂ} (hk : MemLp k 2 volume) :
    ⇑(asVec k) =ᵐ[volume] k := by
  rw [asVec,dif_pos hk]
  exact hk.coeFn_toLp

def coeff (a s : ℝ) : ℂ := ((2*π:ℝ):ℂ) * (a + s * Complex.I)
def part (S : Set ℝ) (z : ℂ) := S.indicator (fun ξ : ℝ => Complex.exp (z*ξ))
def left (a s : ℝ) := part (Iic 0) (coeff a (-s))
def right (a s : ℝ) := part (Ioi 0) (coeff (-a) (-s))
def probe (a s : ℝ) : H := 𝓕⁻ (asVec (left a s) + asVec (right a s))

theorem part_lp {S : Set ℝ} (hs : MeasurableSet S) {z : ℂ}
    (hi : IntegrableOn (fun ξ : ℝ => Complex.exp (z*ξ)) S)
    (hj : IntegrableOn (fun ξ : ℝ => exp (2*z.re*ξ)) S) :
    Integrable (part S z) ∧ MemLp (part S z) 2 volume := by
  have hk := (integrable_indicator_iff hs).mpr hi
  refine ⟨hk,(memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mpr ?_⟩
  apply ((integrable_indicator_iff hs).mpr hj).congr
  filter_upwards with ξ
  by_cases h : ξ ∈ S
  · simp only [indicator_of_mem h,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,sq,← Real.exp_add]
    ring_nf
  simp [indicator_of_notMem h]

variable {a : ℝ}

theorem coeff_pos (ha : 0 < a) (s : ℝ) : 0 < (coeff a s).re := by
  simp [coeff]
  positivity

theorem coeff_neg (ha : 0 < a) (s : ℝ) : (coeff (-a) s).re < 0 := by
  simpa [coeff] using coeff_pos ha s

theorem left_lp (ha : 0 < a) (s : ℝ) :
    Integrable (left a s) ∧ MemLp (left a s) 2 volume :=
  part_lp measurableSet_Iic (integrableOn_exp_mul_complex_Iic (coeff_pos ha _) _)
    (integrableOn_exp_mul_Iic (mul_pos two_pos (coeff_pos ha _)) _)

theorem right_lp (ha : 0 < a) (s : ℝ) :
    Integrable (right a s) ∧ MemLp (right a s) 2 volume :=
  part_lp measurableSet_Ioi (integrableOn_exp_mul_complex_Ioi (coeff_neg ha _) _)
    (integrableOn_exp_mul_Ioi (mul_neg_of_pos_of_neg two_pos (coeff_neg ha _)) _)

theorem project_probe (ha : 0 < a) (s : ℝ) :
    filled (probe a s) = 𝓕⁻ (asVec (left a s)) := by
  rw [filled,probe,fourier_fourierInv_eq]
  congr 1
  apply Lp.ext
  filter_upwards [NullFermion.sea_ae (asVec (left a s)+asVec (right a s)),
    Lp.coeFn_add (asVec (left a s)) (asVec (right a s)),asVec_ae (left_lp ha s).2,
    asVec_ae (right_lp ha s).2] with ξ hc hd hl hr
  rw [hc]
  by_cases h : ξ ≤ 0
  · rw [indicator_of_mem (show ξ ∈ Iic (0:ℝ) from h),hd,Pi.add_apply,hr]
    simp [right,part,not_lt.mpr h]
  rw [indicator_of_notMem (show ξ ∉ Iic (0:ℝ) from h),hl]
  simp [left,part,h]

theorem wave_part {S : Set ℝ} (hs : MeasurableSet S) (a s y : ℝ) :
    NullFermion.wave (part S (coeff a (-s))) y =
      ∫ ξ : ℝ in S, Complex.exp (coeff a (y-s) * ξ) := by
  rw [NullFermion.wave,Real.fourierInv_eq,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases h : ξ ∈ S
  · simp only [part,indicator_of_mem h,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,
      Real.inner_apply,← Complex.exp_add,coeff]
    push_cast
    congr 1
    ring
  simp [part,indicator_of_notMem h]



theorem sea_eq (ha : 0 < a) (z : ℝ) : minusSea a z = 1 / coeff a z := by
  change (∫ ξ : ℝ in Iic 0, Complex.exp (coeff a z * ξ)) = _
  rw [integral_exp_mul_complex_Iic (coeff_pos ha z)]
  simp

theorem flip_sea (ha : 0 < a) (s y : ℝ) :
    conj (minusSea a (y-s)) = minusSea a (s-y) := by
  simp [sea_eq ha,coeff,map_ofNat]
  ring_nf

theorem half_ae (ha : 0 < a) (s : ℝ) :
    ⇑(filled (probe a s)) =ᵐ[volume] fun y => minusSea a (y-s) := by
  rw [project_probe ha]
  apply (inverse_ae (left_lp ha s).1 (asVec_ae (left_lp ha s).2)).trans
  exact Eventually.of_forall fun y => wave_part measurableSet_Iic a s y

def poisson (a u : ℝ) := a/(π*(a^2+u^2))

theorem poisson_eq (ha : 0 < a) (z : ℝ) :
    2*(minusSea a z).re = poisson a z := by
  simp [sea_eq ha,coeff,Complex.normSq_apply,poisson]
  have hp : 0 < a^2+z^2 := by positivity
  field_simp

theorem probe_ae (ha : 0 < a) (s : ℝ) :
    ⇑(probe a s) =ᵐ[volume] fun y => (poisson a (y-s) : ℂ) := by
  have h₁ := half_ae ha s
  rw [project_probe ha] at h₁
  have he : probe a s = 𝓕⁻ (asVec (left a s)) + (𝓕⁻ (asVec (right a s)) : H) := by
    simp [probe]
  rw [he]
  filter_upwards [Lp.coeFn_add (𝓕⁻ (asVec (left a s))) (𝓕⁻ (asVec (right a s))),
    h₁,inverse_ae (right_lp ha s).1 (asVec_ae (right_lp ha s).2)] with y hy hl hr
  have ht : NullFermion.wave (right a s) y = conj (minusSea a (y-s)) := by
    rw [right,wave_part measurableSet_Ioi,integral_exp_mul_complex_Ioi (coeff_neg ha _),
      flip_sea ha,sea_eq ha]
    have ha' : coeff (-a) (y-s) = -coeff a (s-y) := by unfold coeff; push_cast; ring
    simp [ha']
  rw [hy,Pi.add_apply,hl,hr,ht,Complex.add_conj,poisson_eq ha]


end
end FromAxioms.LocalReset
