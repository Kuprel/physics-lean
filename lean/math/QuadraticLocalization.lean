import math.PacketLocalization
import math.QuadraticProfiles
import math.QuadraticPulse

/-!
# Spatially localized bilocal sources

Each temporal component has its own centre on one common space of
packet pairs. The centres may coincide. The weights have unit integral
and are real, so conjugation acts only on the temporal coefficients.
-/
namespace Theory.QuadraticWords.Pulse
noncomputable section
set_option autoImplicit false
open MeasureTheory PacketLocalization CompactDrive Filter
open scoped ContDiff

variable {H I Y : Type} [NormedAddCommGroup H] [MetricSpace Y]
  {x : I → H} (J : Pulse I) {L : Y → Fin 2 → I}
  (c : ∀ i, Continuous fun y => x (L y i))

def component (j : Fin J.n) : Profile x Y where
  legs := L
  current s _ := J.profile.val s j
  packets := c
  regular := ((continuous_apply j).comp J.profile.property.1.continuous).comp continuous_fst
  compact := by
    obtain ⟨R,p,e⟩ := covered J.profile
    exact ⟨R,p.le,fun s h _ => congrFun (e s h) j⟩

variable [MeasurableSpace Y] {μ : Measure Y} {a : Fin J.n → Y}
  (w : ∀ j, Weights μ (a j))

def localized (n : ℕ) : Profile x Y where
  legs := L
  current s y := ∑ j, ((w j).val n y : ℂ) * J.profile.val s j
  packets := c
  regular := continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (((w j).regular n).comp continuous_snd)).mul
      (J.component c j).regular
  compact := by
    obtain ⟨R,p,e⟩ := covered J.profile
    exact ⟨R,p.le,fun s h y => by simp [e s h]⟩

theorem localized_covers {R : ℝ} (e : Covers J.profile R) (n : ℕ) :
    (J.localized c w n).covers R := by
  intro s h y
  simp [localized,e s h]

theorem localized_support (s : ℝ) (n : ℕ) (y : Y)
    (h : ∀ j, radius n ≤ dist y (a j)) : (J.localized c w n).current s y = 0 := by
  simp only [localized]
  apply Finset.sum_eq_zero
  intro j _
  rw [(w j).outside n y (h j),Complex.ofReal_zero,zero_mul]

theorem localized_smooth (n : ℕ) (y : Y) :
    ContDiff ℝ ∞ (fun s => (J.localized c w n).current s y) := by
  simp only [localized]
  apply ContDiff.sum
  exact fun j _ => contDiff_const.mul (contDiff_pi.mp J.profile.property.1 j)

variable [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure μ]

theorem localized_bound (n : ℕ) (s : ℝ) :
    ∫ y, ‖(J.localized c w n).current s y‖ ∂μ ≤ ∑ j, ‖J.profile.val s j‖ := by
  have i (j : Fin J.n) : Integrable (fun y => (w j).val n y * ‖J.profile.val s j‖) μ :=
    ((w j).integrable n).mul_const _
  calc
    _ ≤ ∫ y, ∑ j, (w j).val n y * ‖J.profile.val s j‖ ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_finsetSum _ fun j _ => i j)
      refine Eventually.of_forall fun y => ?_
      change ‖∑ j, ((w j).val n y : ℂ) * J.profile.val s j‖ ≤ ∑ j, (w j).val n y * ‖J.profile.val s j‖
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((w j).positive n y)]
    _ = _ := by
      rw [integral_finsetSum _ fun j _ => i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const,(w j).mass,one_mul]

end
end Theory.QuadraticWords.Pulse
