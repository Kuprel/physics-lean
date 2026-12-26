import math.NullWaveBounds
import physics.NullModeBounds

/-!
# Bounds uniform in the transverse position

Control each summand by a square integrable function of position
times an integrable function of affine distance with finite first
moment. Finite linear combinations retain these properties.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

variable {F G P Q : ℂ → ℝ → ℂ}

theorem simple_bounds (v : Mode) (g : Sheet) (ℏ : ℝ) :
    Bounds ((simple v g).profile ℏ) ((simple v g).current ℏ) := by
  obtain ⟨L,hL,h,k⟩ := v.uniform ℏ
  let a := fun z : ℂ => g (z.re,z.im)
  have ca : Continuous a := g.continuous.comp (continuous_re.prodMk continuous_im)
  have ia : MemLp a 2 volume :=
    (g.memLp 2 two_ne_zero volume).comp_measurePreserving volume_preserving_equiv_real_prod
  have cv : Continuous (v.potential ℏ) :=
    continuous_iff_continuousAt.mpr fun u => (v.potential_deriv ℏ u).continuousAt
  have e : (simple v g).profile ℏ = fun z u => a z * v.potential ℏ u :=
    funext fun _ => funext fun _ => Mode.potential_times _ _ _ _
  have d : (simple v g).current ℏ = fun z u => a z * v.current ℏ u :=
    funext fun _ => funext fun _ => Mode.current_times _ _ _ _
  rw [e,d]
  refine ⟨(ca.comp continuous_fst).mul (cv.comp continuous_snd),
    (ca.comp continuous_fst).mul ((v.current_cont ℏ).comp continuous_snd),
    fun z => ‖a z‖*L,fun u => ‖v.current ℏ u‖,ia.norm.mul_const _,
    (v.current_integrable ℏ).norm,v.current_first ℏ,
    fun z => mul_nonneg (norm_nonneg _) (zero_le_one.trans hL),fun _ => norm_nonneg _,?_,?_,?_⟩
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
  · intro z u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (k u) (norm_nonneg _)
  intro z u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hL) (norm_nonneg _)

end Core

end
end Theory.NullStress
