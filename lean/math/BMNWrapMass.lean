import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A real-line integral with the one-particle measure dx/(2π)
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
variable {f g : ℝ → ℝ} {a b : ℝ}

/-- The value is recorded in the normalization of the virtual-particle sum. -/
def Mass (f : ℝ → ℝ) (a : ℝ) := Integrable f ∧ ∫ x, f x = (2*π)*a

theorem Mass.value (m : Mass f a) :
    (∫ x, f x)/(2*π) = a := by
  rw [m.2,mul_div_cancel_left₀ _ (by positivity)]

theorem Mass.add (m : Mass f a) (n : Mass g b) :
    Mass (fun x => f x+g x) (a+b) := by
  exact ⟨m.1.add n.1,by rw [integral_add m.1 n.1,m.2,n.2,mul_add]⟩

theorem Mass.scale (m : Mass f a) (c : ℝ) :
    Mass (fun x => c*f x) (c*a) := by
  exact ⟨m.1.const_mul _,by rw [integral_const_mul,m.2]; ring⟩

theorem Mass.congr (m : Mass f a) (e : ∀ᵐ x, f x = g x) (h : a = b) : Mass g b :=
  ⟨m.1.congr e,by rw [← integral_congr_ae e,m.2,h]⟩

def Primitive (f : ℝ → ℝ) (a : ℝ) :=
  ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧ F 0 = 0 ∧ Tendsto F atTop (𝓝 (π*a))

theorem Primitive.mass (d : Primitive f a) (even : ∀ x, f (-x) = f x) (p : ∀ x, 0 ≤ f x) :
    Mass f a := by
  obtain ⟨F,h,z,t⟩ := d
  have r := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => h x) (fun x _ => p x) t
  have l : IntegrableOn f (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    rw [← integrable_indicator_iff measurableSet_Iio]
    have i := ((integrable_indicator_iff measurableSet_Ioi).mpr r).comp_neg
    rw [show (Iio 0).indicator f = (fun x => (Ioi 0).indicator f (-x)) by
      funext x
      simp only [indicator,mem_Ioi,neg_pos,mem_Iio,even]]
    exact i
  have E := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => h x) r t
  have L := integral_comp_neg_Iic 0 f
  simp only [even,neg_zero] at L
  constructor
  · rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ))]
    exact l.union r
  rw [← setIntegral_univ,← Iic_union_Ioi (a := (0:ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi l r,L,E,z]
  ring

end
end Theory.PlaneWave.Wrapping
