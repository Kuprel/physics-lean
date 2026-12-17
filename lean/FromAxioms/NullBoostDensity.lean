import FromAxioms.NullCoreBounds
import FromAxioms.NullModularProbe

/-!
# Integrability of the moving field and its boost derivative

Work with a bounded measurable displacement of the original cut.
The moving coordinate has velocity bounded by a constant times the
affine distance plus the displacement bound.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

def velocity (b u s : ℝ) := (Real.exp (2*π*s)*(2*π)) * (u-b)

theorem zoom_velocity (b u s : ℝ) : HasDerivAt (zoom b u) (velocity b u s) s := by
  unfold zoom
  simpa [velocity] using
    ((((hasDerivAt_id' s).const_mul (2*π)).exp).mul_const (u-b)).const_add b

def rate := Real.exp (2*π) * (2*π)

theorem velocity_bound {b u s T : ℝ} (h : ‖b‖ ≤ T) (hs : s < 1) :
    ‖velocity b u s‖ ≤ rate * (‖u‖ + T) := by
  have e : Real.exp (2*π*s) ≤ Real.exp (2*π) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hs.le)
  rw [velocity,norm_mul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity))
    ((norm_sub_le _ _).trans (add_le_add_right h _)) (norm_nonneg _) (by unfold rate; positivity)

variable (v : Core) (ℏ : ℝ) (b : ℂ → ℝ)

def raw (s : ℝ) (p : ℝ × ℂ) :=
  v.derivative ℏ p.2 p.1 * v.solution ℏ p.2 (zoom (b p.2) p.1 s)

def response (s : ℝ) (p : ℝ × ℂ) :=
  v.derivative ℏ p.2 p.1 *
    (v.derivative ℏ p.2 (zoom (b p.2) p.1 s) * velocity (b p.2) p.1 s)

theorem response_deriv (s : ℝ) (p : ℝ × ℂ) :
    HasDerivAt (fun r => v.raw ℏ b r p) (v.response ℏ b s p) s :=
  ((v.solution_deriv ℏ p.2 _).comp s (zoom_velocity (b p.2) p.1 s)).const_mul _

theorem measurable_zoom (h : Measurable b) (s : ℝ) :
    Measurable (fun p : ℝ × ℂ => (p.2,zoom (b p.2) p.1 s)) := by
  unfold zoom
  fun_prop

private theorem measurable_product (h : Measurable b) (s : ℝ)
    (f g : ℂ → ℝ → ℝ)
    (u : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (w : Continuous (fun p : ℂ × ℝ => g p.1 p.2)) :
    Measurable (fun p : ℝ × ℂ => f p.2 p.1 * g p.2 (zoom (b p.2) p.1 s)) := by
  have i := u.measurable.comp (show Measurable (fun p : ℝ × ℂ => (p.2,p.1)) from
    measurable_snd.prodMk measurable_fst)
  have j := w.measurable.comp (measurable_zoom b h s)
  exact i.mul j

theorem measurable_raw (h : Measurable b) (s : ℝ) : Measurable (v.raw ℏ b s) :=
  measurable_product b h s (v.derivative ℏ) (v.solution ℏ) (v.derivative_cont ℏ)
    (v.solution_cont ℏ)

theorem measurable_response (h : Measurable b) (s : ℝ) : Measurable (v.response ℏ b s) := by
  have g : Measurable (fun p : ℝ × ℂ => velocity (b p.2) p.1 s) := by
    unfold velocity
    fun_prop
  exact ((v.derivative_cont ℏ).measurable.comp (measurable_snd.prodMk measurable_fst)).mul
    (((v.derivative_cont ℏ).measurable.comp (measurable_zoom b h s)).mul g)

theorem raw_integrable (h : Measurable b) (s : ℝ) :
    Integrable (v.raw ℏ b s) ((volume : Measure ℝ).prod (volume : Measure ℂ)) := by
  obtain ⟨A,B,i,j,_,a,_,f,_,d⟩ := v.bounds ℏ
  refine (j.mul_prod i.integrable_sq).mono' (Measurable.aestronglyMeasurable (measurable_raw v ℏ b h s))
    (ae_of_all _ fun p => ?_)
  rw [raw,norm_mul]
  exact (mul_le_mul (d p.2 p.1) (f _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (d p.2 p.1))).trans_eq (by ring)

theorem response_bound {T : ℝ} (h : ∀ z, ‖b z‖ ≤ T) :
    ∃ g : ℝ × ℂ → ℝ, Integrable g ((volume : Measure ℝ).prod (volume : Measure ℂ)) ∧
      ∀ p s, s < 1 → ‖v.response ℏ b s p‖ ≤ g p := by
  obtain ⟨A,B,i,j,k,a,_,_,f,d⟩ := v.bounds ℏ
  have l : Integrable (fun u => (‖u‖ + T) * B u) := by
    simp only [add_mul]
    exact k.add (j.const_mul _)
  refine ⟨_,(l.mul_prod i.integrable_sq).const_mul rate,?_⟩
  intro p s hs
  rw [response,norm_mul,norm_mul]
  apply le_trans (mul_le_mul (d p.2 p.1)
    (mul_le_mul (f _ _) (velocity_bound (h p.2) hs) (norm_nonneg _) (a p.2))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (d p.2 p.1)))
  exact le_of_eq (by ring)

end Core

end
end FromAxioms.NullStress
